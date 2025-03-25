import Test.Matrix
namespace Matrix
set_option diagnostics true
section GaussianElimination
#check List.range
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

def m : Matrix (Fin 3) (Fin 3) ℚ    := ![![2,-1,0],![-1,2,-1],![3,-1,2]]
#eval Gaussian_elimination (hm := by linarith) (hn := by linarith) m -- !![3, -1, 2; 0, (5 : Rat)/3, (-1 : Rat)/3; 0, 0, (-7 : Rat)/5]
#eval row_update_by_eleRowAdd (m) (1) (0) (Fin.zero_lt_one) (0) -- !![2, -1, 0; 0, (3 : Rat)/2, -1; 0, (1 : Rat)/2, 2]
-- -(-1/2)= 1/2 [1,-1/2,0]
def M: Matrix (Fin 3) (Fin 4) ℚ := ![![2,1,-1,8],![-3,-1,2,-11],![-2,1,2,-3]]
#eval Gaussian_elimination (hm := by linarith) (hn := by linarith) M
end GaussianElimination
