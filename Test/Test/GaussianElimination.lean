import Test.Matrix
import Paperproof
namespace Matrix
universe u
variable {R : Type u}
set_option diagnostics true
section GaussianElimination
-- #check List.range
/-- 矩阵某一列的某一段中绝对值最大的第一个行下标-/
def row_index_col_max_abs_arg [LinearOrderedField R] {m n : ℕ } (A : Matrix (Fin m) (Fin n) R) (i : Fin m ) (j : Fin n ) :Option (Fin m)  :=
  --List.argmax (f := fun i => abs (A i j)) (l := (Finset.univ.sort (· ≤ ·)).filter ) -- l = [i,...,m]
  List.argmax (f := fun i => abs (A i j)) (l := (Finset.filter (fun ti => ti ≥ i) (Finset.univ)).sort (· ≤ ·) )-- l = [i,...,m]

#eval row_index_col_max_abs_arg m1' 1 0 -- some 2

/--辅助函数，从i到最后行进行elementary row addition ti x的操作-/
def row_update_by_eleRowAdd [Field R] {m n : ℕ } (A : Matrix (Fin m) (Fin n) R) (i : Fin m ) (ti : Fin m) (hi': ti < i) (k : Fin n) : Matrix (Fin m) (Fin n) R :=
  if h1: i < m then
    let A' := A.elementary_row_addition (j := i) (i := ti) (hij := ne_of_lt hi') (x := - A i k / A ti k )
    /-不是最后一行，继续下一行操作-/
    if h2: i + 1 <m  then
      let isucc := (Fin.mk (i+1) (h2))
      have hi'' : ti < isucc := by
        unfold isucc
        apply lt_trans hi'
        apply Fin.lt_succ
      row_update_by_eleRowAdd A' isucc (ti := ti) (hi' :=hi'' ) (k := k)
    /-是最后一行-/
    else A'
  else A
/-
Fin：有限类型，表示0-(n-1)的整数集合
Fintype：有限类型类
-/
/-
# Gaussian_elimination: 高斯消元转化为行阶梯矩阵row-echelon form
算法伪代码参照:https://en.wikipedia.org/wiki/Gaussian_elimination#Definitions_and_example_of_algorithm
-/
#check Fin 2
#check Fin.cast
def elimination_loop [LinearOrderedField R]  [Inhabited R] {m n : ℕ } (A : Matrix (Fin m) (Fin n) R) (h : Fin m) (k: Fin n ) : Matrix (Fin m) (Fin n) R :=
  if  h <  m && k < n then
      /- Find the k-th pivot -/
      let i_max : Option (Fin m):= row_index_col_max_abs_arg A h k-- argmax (i = h ... m,abs (A [i,k]))
      match i_max with
      | none => panic "no pivot" -- panic 加Inhabited
      | some i_max' =>
      /-no pivot in this column, pass to the next column-/
        if A i_max' k = 0 then
        /-不是最后一列，继续下一列-/
          if hk : k + 1 < n then elimination_loop (A) (h) (Fin.mk (k + 1) (hk)) -- k' + 1
          else A
        else
          /-存在pivot-/
          let A' := A.elementary_row_switch h i_max'
          /-不是最后一行-/
          if h1: h +1 < m then -- then后边需要有返回结果的类型语句
              /- Do for all  rows below pivot-/
            let hsucc := (Fin.mk (h+1) (h1))
            /-下面的行+ （- A i k / A h k） * A h-/
            let A'' :=row_update_by_eleRowAdd A' hsucc (h) (hi':= by {unfold hsucc;apply Fin.lt_succ}) (k := k)
            /-不是最后一列，继续循环-/
            if hk : k + 1 < n then
              elimination_loop (A'') (hsucc) (Fin.mk (k + 1) (hk)) -- k' + 1
            else A''
          else A'
  else A

def Gaussian_elimination  [LinearOrderedField R] [Inhabited R] {m n : ℕ } (hm : m > 0) (hn : n > 0) (A : Matrix (Fin m) (Fin n) R): Matrix (Fin m) (Fin n) R :=
  let h : Fin m := Fin.mk (0) hm /-Initialization of the pivot row-/
  let k : Fin n:= Fin.mk (0) hn /-Initialization of the pivot column -/
  elimination_loop A h k
/--行阶梯矩阵-/
def row_echelon_form_from_Gaussian_eli [LinearOrderedField R] [Inhabited R] {m n : ℕ } (hm : m > 0) (hn : n > 0) (A : Matrix (Fin m) (Fin n) R): Matrix (Fin m) (Fin n) R := Gaussian_elimination hm hn A

def m : Matrix (Fin 3) (Fin 3) ℚ    := ![![1,2,1],![2,1,-1],![1,5,4]]
#eval Gaussian_elimination (hm := by linarith) (hn := by linarith) m --!![2, 1, -1; 0, (9 : Rat)/2, (9 : Rat)/2; 0, 0, 0]

-- def m : Matrix (Fin 3) (Fin 3) ℚ    := ![![2,-1,0],![-1,2,-1],![3,-1,2]]
-- #eval Gaussian_elimination (hm := by linarith) (hn := by linarith) m -- !![3, -1, 2; 0, (5 : Rat)/3, (-1 : Rat)/3; 0, 0, (-7 : Rat)/5]
-- #eval row_update_by_eleRowAdd (m) (1) (0) (Fin.zero_lt_one) (0) -- !![2, -1, 0; 0, (3 : Rat)/2, -1; 0, (1 : Rat)/2, 2]
-- -- -(-1/2)= 1/2 [1,-1/2,0]
-- def M: Matrix (Fin 3) (Fin 4) ℚ := ![![2,1,-1,8],![-3,-1,2,-11],![-2,1,2,-3]]
-- #eval Gaussian_elimination (hm := by linarith) (hn := by linarith) M
end GaussianElimination
section GaussJordanElimination
/--辅助函数，从当前行进行到0行elementary row addition ti x的操作-/
def backwards_row_update [Field R] {m n : ℕ } (A : Matrix (Fin m) (Fin n) R) (hm : m > 0) (hn : n > 0)(i : Fin m) (ti : Fin m) (k : Fin n): Matrix (Fin m) (Fin n) R :=
  if hi: ti > i then
    let A' := A.elementary_row_addition (j := i) (i := ti) (hij := ne_of_gt hi) (x := - A i k / A ti k )
    /-不是最后一行，继续下一行操作-/
    if h2: ti > i.succ then
      if h2' :i.1 + 1 < m then
        let isucc := (Fin.mk (i.1 +1) h2')
        backwards_row_update A' hm hn (isucc) ti k
      else A'
    else A'
  else A
def m2' : Matrix (Fin 3) (Fin 3) ℚ    := ![![2,-1,0],![-1,2,-1],![0,0,1]]
#eval backwards_row_update (m2') (hm := by linarith) (hn := by linarith) (0) (2) (2) -- !![2, -1, 0; -1, 2, 0; 0, 0, 1]
/--回代-/
def Jordan_elimination_loop [LinearOrderedField R] [Inhabited R] {m n : ℕ } (A : Matrix (Fin m) (Fin n) R) (hm: m>0) (hn:n>0) (h : Fin m) (k: Fin n ) (hh : h< m) (hk : k<n): Matrix (Fin m) (Fin n) R :=
    /-不是矩阵第一行-/
  if  h.1 >  0  then
     /-当前主元为0，进行上一行-/
    if h1 :A h k = 0 then
      if h.1 -1 ≥ 0 && k.1 -1 ≥ 0 then
        have h_lt : (h.1 -1) < m  := by
          exact tsub_lt_of_lt hh
        have k_lt : (k.1 - 1) < n := by
          exact tsub_lt_of_lt hk
        let hpred := Fin.mk (h.1 - 1) h_lt
        let kpred := Fin.mk (k.1 - 1) k_lt
        Jordan_elimination_loop A hm hn (h := hpred) (k := kpred) (hh := h_lt) (hk := k_lt)
      else A
    /-当前主元A h h-/
    else
      /-归一化主元-/
      let A' := A.elementary_row_multiplication (i := h) (x := 1 / A h k) (hx := one_div_ne_zero h1)
    /-让主元列上方所有非零元素化为0-/
      let i := Fin.mk (0) (hm)
      let A'' := backwards_row_update A' (hm := hm) (hn := hn) (i := i) (ti := h) (k := k)
      /-不是矩阵第一行-/
      if h.1 -1 ≥ 0  then
        have h_lt : (h.1 -1) < m  := by
          exact tsub_lt_of_lt hh
        have k_lt : (k.1 - 1) < n := by
          exact tsub_lt_of_lt hk
        let hpred := Fin.mk (h.1 - 1) h_lt
        let kpred := Fin.mk (k.1 - 1) k_lt
        Jordan_elimination_loop A'' hm hn (h := hpred) (k := kpred) (hh := h_lt) (hk := k_lt)
      else A''
  else A
/--Gauss_Jordan_elimination得到简化行阶梯矩阵-/
def GaussJordan_elimination [LinearOrderedField R] [Inhabited R] {m n : ℕ } (hm : m > 0) (hn : n > 0) (A : Matrix (Fin m) (Fin n) R): Matrix (Fin m) (Fin n) R :=
  let A' := Gaussian_elimination hm hn A
  let h : Fin m := Fin.mk (m.pred) (Nat.pred_lt (Nat.ne_of_gt hm)) /-Initialization of the pivot row-/
  let k : Fin n:= Fin.mk (n.pred) (Nat.pred_lt (Nat.ne_of_gt hn)) /-Initialization of the pivot column -/
  /-m小,m为主元索引-/
  if hh': m ≤  n then
    have hm' : m.pred < n := by
      apply lt_of_lt_of_le
      apply Nat.pred_lt
      apply ne_of_gt hm
      apply hh'
    let k1 : Fin n := Fin.mk (m.pred) (hm')
    Jordan_elimination_loop A' hm hn h k1 (hh := h.2) (hk := k1.2)
  else
     have hm' : n.pred < m := by
      apply lt_of_lt_of_le
      apply Nat.pred_lt
      apply ne_of_gt hn
      exact Nat.le_of_not_le hh'
    let h1 : Fin m := Fin.mk (n.pred) (hm')
    Jordan_elimination_loop A' hm hn h1 k (hh := h1.2) (hk := k.2)

def reduced_echelon_form_from_GaussJordan_eli [LinearOrderedField R] [Inhabited R] {m n : ℕ } (hm : m > 0) (hn : n > 0) (A : Matrix (Fin m) (Fin n) R): Matrix (Fin m) (Fin n) R := GaussJordan_elimination hm hn A
#eval GaussJordan_elimination (hm := by linarith) (hn := by linarith) m -- !![2, 0, -2; 0, 1, 1; 0, 0, 0]
def Mex : Matrix (Fin 4) (Fin 4) ℚ    := ![![1,4,10,0],![7,8,18,4],![17,18,40,10],![3,7,13,1]]
#eval GaussJordan_elimination (hm := by linarith) (hn := by linarith) Mex -- !![17, 0, 0, (68 : Rat)/5; 0, 1, 0, (-1 : Rat)/5; 0, 0, 1, 0; 0, 0, 0, 0]
end GaussJordanElimination

