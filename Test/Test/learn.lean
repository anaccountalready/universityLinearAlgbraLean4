/-常用cl

-/
namespace hello
def hello := "world"
def p:Nat × Nat := sorry

#check p.2
#check Nat
#check Nat → Nat → Bool
set_option diagnostics true
end hello
-- type theory
namespace type_theory
universe u
def F (α : Type u) : Type u := Prod α α
#check F (Type 1) -- Type 2
#check F Type -- Type 1
#check F -- Type u → Type u
def G.{v} (α : Type v) : Type v :=Prod α α
#check G -- Type v → Type v
#check Prod
end type_theory

-- function abstraction
namespace function_abs
universe u
#check (fun (x : Nat) => Nat) -- Nat → Type
#check (λ x:Nat => x+5) --Nat → Nat
#check (λ x => x+5) --Nat → Nat
#eval (λ (x: Nat)=> x+2) 1

#check (fun (x: Nat) => fun (y:Bool) => if not y then x+1 else  x+2) --Nat → Bool → Nat
#check (fun(x:Nat) (y:Bool) => if not y then x+1 else  x+2) -- Nat → Bool → Nat
#check (fun  x y => if not y then x+1 else  x) -- Nat → Bool → Nat
#eval (fun  x:Nat => fun y:Bool => if not y then x+1 else  x+2) 1 false

def getNatString (n : Nat) : String := toString n
def stringNotEmpty (s : String) : Bool := s.length >0

#check getNatString -- Nat → String
#eval getNatString 1 -- "1"
#check (stringNotEmpty (getNatString 3)) -- Bool
#check (fun (x : Nat) => getNatString x) -- Nat → String
#check (fun (x:Nat) => stringNotEmpty (getNatString x) ) -- Nat → Bool
-- leave off type notation
#check (fun x => stringNotEmpty (getNatString x)) -- Nat → Bool
#check Type u -- Type (u+1)

#check (fun (f:Nat → String) (g:String → Bool) (x:Nat) => g (f x)) --(Nat → String) → (String → Bool) → Nat → Bool
#check (fun (x:Nat) (f: String → Bool) (g: Nat → String)  => f (g x)) -- Nat → (String → Bool) → (Nat → String) → Bool

#eval (fun x y =>x) 1 2
#check ((fun (α β γ :Type) (f: α → β )  (g : γ  → α ) (x: γ ) => f ( g x ))  String Bool Nat  stringNotEmpty getNatString 1)--Bool

end function_abs
-- Definition
namespace definition
def first_def : Nat → String := function_abs.getNatString
#eval first_def 1 --"1"

#check (fun (x: Nat) (z:Nat)  (y :Bool)=> if y then x else z) -- Net → Bool → Nat → Nat
#check (fun x y:Nat => if x>y then x else y) --Nat → Nat → Nat
-- Lean 可以根据已给的推出类型，不过最好还是写好，当 类型不匹配就会报错
def max_of_two  : Nat → Nat → Nat :=
  fun x y => if x > y then x else y
def Max_Of_Two :=
  fun (x:Nat) y => if x > y then x else y
def succ (x:Nat) :Nat := x+1
#eval succ 1

def fun1 := λ  x:Nat => x+x
def fun2 (x y:Nat)  : Nat := x+y
def fun3 : Nat -> Nat := fun x => x+x
def f := 1
#eval f

def add := λ  (x y:Nat) => x+y
def add1 (x y :Nat) := x+y
def add2 (x:Nat) (y:Nat) :=x+y
#eval add2 (fun1 3) 2+1 --9

def addTwice (f: Nat → Nat )(x : Nat ) :Nat:=
  f (f x)
#eval addTwice fun1 1 --4

def compose (α β γ :Type) (f: α → β ) (g : γ → α ) (x: γ ):β := f (g x)

#eval compose Nat Nat Nat fun1 fun3 f --4

#check let y :=2+1; y*y
def twice_double :Nat:=
  let y:= 2+3
  let z := 2-1;y*y+z
#eval twice_double --26

--？？？？？？？？？？？？？？？？？？？？？？？？？？
#eval ((fun a:Nat => a * a) 1+4) --5 = 1+4*1+4不对,省了后面的东西
#eval ((fun a:Nat => a + a) 1+4) --6 = 1+4+1+4不对
#eval ((fun a:Nat => a * a) (1+4)) --25

def curiosity :Nat:=
    let x := 1+2
    let y := x+1;let z:=y+1
    x+y+z
#eval curiosity -- 12
-- foo 会进行类型检查，但是bar不会
def foo := let a := Nat; fun x : a => x + 2 --
#eval foo 1
#eval (fun a:Nat => a+a) 1+1 -- 3
    #eval (fun a:Nat => a*a) 1+1 -- 1 1+1*1
    #eval (fun a:Nat => a*a) (1+1) -- 4
    #eval let a:=1+1;a*a
/-
  def bar := (fun a => fun x : a => x + 2) Nat
-/

-- variables and Definitions
/-错误，应该不能具体指明类型
 variable (α : Nat) (β :Bool) (γ :String)
variable (f : α → α ) -/
-- variable (α β γ :Type)
-- variable (f :α → β ) (g : γ → α ) (h : α → α ) (i: β → γ )
-- variable (x: γ ) (y: α ) (z: β )

-- 感觉对于这种泛型，只能包含不能进行加减???
-- def double : α  := y + y -- 报错
-- def do_complexe : β :=
--   f ( h (g (i z)))
--   def do_complexe1 : β :=
--   f ( h (g x))
-- def do_trice : α:=
--   (h ( h (h y) ) )
-- def do_twice :α :=
--   (h (h y))
-- def do_som : β :=
--   (f (g x))
-- #print do_twice -- (α : Type) → (α → α) → α → α (顺序是按照variable的声明顺序写的)
-- #print do_som -- (α β γ : Type) → (α → β) → (γ → α) → γ → β
-- #print do_trice --(α : Type) → (α → α) → α → α
-- #print do_complexe -- (α β γ : Type) → (α → β) → (γ → α) → (α → α) → (β → γ ) → β  → β
-- #print do_complexe1-- (α β γ : Type) → (α → β) → (γ → α) → (α → α) → γ → β
#eval (λ x:Nat => x+x) 1
section outer
variable (α β γ :Type)
variable (f : γ → α ) (g : α → α )
variable (x: γ ) (y: α ) (z: β ) (q:α )
def e: α := g y
-- def double : α  := y + y -- 报错
def double : α  := y
section

variable (g : γ → α ) (h : α → α ) (i: β → γ )
variable (x: γ ) (y: α ) (z: β )
def e1: α := g x
end
end outer
#eval e Nat (double Nat) 1
#eval e1  Nat Bool (λ x=> if x then 1 else 0) false
#check (Type → Type) -- Type 1
#check @List.nil -- {α : Type u_1} → List α
#check @List.cons -- {α : Type u_1} → α → List α → List α
#check @List.length --  {α : Type u_1} → List α → Nat
#check @List.append  -- {α : Type u_1} → List α → List α → List α
end definition
-- dependent type
namespace dependentType
universe u1 v

--??????????????????????????????????????????????????????
--此处的返回类型不能删除
def f1 (α : Type u) (β : α → Type v) (a : α) (b : β a) : (a : α) × β a :=
  ⟨a, b⟩

--此处的返回类型可以删除
def g (α : Type u) (β : α → Type v) (a : α) (b : β a) : Σ a : α, β a :=
  Sigma.mk a b

def h1 (x : Nat) : Nat :=
  (f1 Type (fun α => α) Nat x).2

#eval h1 5 -- 5

def h2 (x : Nat) : Nat :=
  (g Type (fun α => α) Nat x).2

#eval h2 5 -- 5
#check List


-- 我觉得Type u指的是任意类型

section
variable (α : Type u)
def Lst :Type u:= List α
def Lst.cons (as :Lst α ) (a:α ): Lst α  := List.cons a as
def Lst.nil :Lst α := List.nil
def Lst.append (as bs :Lst α ):Lst α := List.append as bs
-- {} 表示里面的参数可以被推断出，不用显示指明
def Lst.cons1 {α :Type u} (as: Lst α ) (a :α ) :Lst α  := List.cons a as
#check Lst.cons -- (α : Type u) → Lst α → α → Lst α
#check List.cons --  {α : Type u} → α → List α → List α  List.cons.{u} {α : Type u} (head : α) (tail : List α) : List α
def as : Lst Nat := Lst.nil _
def bs : Lst Nat := Lst.cons1  (Lst.cons _ (Lst.nil _) 5) 6
def cs : Lst Nat := Lst.append _ as bs
#eval bs
#eval as
#eval cs
end

section
variable {α : Type u}
variable (a : α )
def ident :α := a
#check @ident
end
-- 错误不知道错在哪里了
-- #check Prod 1 2
-- def ff {α : Type } (x : α )  := Prod x x

-- {} 的应用
def self.{c} {α :Type c} (x : α ): α  := x
#eval self 1
#eval self "us"

#check (List.nil : List Nat) -- List Nat
#check (id: Nat → Nat) --Nat → Nat   {α : Sort u} → α → α

#check id -- {α :Sort u} α → α
#check @id -- {α : Sort u_1} → α → α
#check id 1 -- Nat
--错误 #check @id 1 -- 1 不能用在 Sort ?u 的类型处
#check @id Bool true -- Bool
end dependentType

namespace PropositionAsTypes
def Implies (p q: Prop) := p → q
#check Implies

section
variable (p q r :Prop)
#check (And p q) -- Prop
#check (Or (And p q) r) -- Prop
#check (Implies (And p r) (Or q r))
end

section
set_option diagnostics true
structure Proof (p : Prop):Type where
  proof : p
#check Proof -- Prop → Type
axiom modus_ponens :
(p q :Prop) → Proof (Implies p q) → Proof p → Proof q
axiom and_comm ( p q : Prop) :
  Proof (Implies (And p q) (Or p q))
-- the fact that the rule for implication in a proof system for natural reduction
-- conrespond exactly to the rules governing abstraction and application for function is an instance of Curry-Howard isomorphism, (oroposition-as-types paradigm)
axiom implies_intro : (p q : Prop) → (Proof p →  Proof q )→ Proof (Implies p q)
variable (p q : Prop)
#check (and_comm p q)
#check implies_intro
variable (t s x: Type u)
#check (fun x => t) s
-- #check t[s/x]
end
section
variable {p : Prop}
variable {q : Prop}
#check fun hp : p => (fun hq : q =>hp)
theorem t1 : p → q → p := fun hp : p => fun hq : q => show p from hp
-- if p and q have been declared as variables, Lean will generalize them for us automatically
theorem t12 : p → q → p := fun (hq :p)(hp :q) => hq
theorem t2 (hp :p) (hq :q) :p := hp
#check @t2
#check t1 -- p → q → p
#check t2 -- p → q → p
axiom hp : p -- 声明p is true，as witnessed by hp
axiom hq : q --
#check hp -- p
#check hq -- q
theorem t3 : q→ p := t2 hp -- 换成t2 hq 也成立
-- theorem t4 : p := t2 hp hq --错误don't know how to synthesize implicit argument 'q' @hq (?m.6600 t4)
variable {α β }
#check t1 -- {p q : Prop} : p → q → p
#check fun x : α   => fun y :β  => x
-- 写成 fun x : (α : Type)  => fun y :β  => x都不行,提示未知 α
#print t1
axiom unsound : False
theorem ex : 1=0 :=
  False.elim unsound
end
section
variable (p q r s: Prop)
theorem t4 (h1 : q → r)(h2 : p → q) : p → r :=
  fun hp : p => h1 (h2 hp)
  -- fun h3 : p =>
  --    show r from h1 (h2 h3)
end

end PropositionAsTypes
namespace PropositionalLogic
variable (p q : Prop)
#check (p → q → p ∧ q)
#check ( ¬ p → p ↔ false)
#check (p ∨ q → q ∨ p)
end PropositionalLogic

namespace conjunction
variable (p q :Prop)
example (hp : p) (hq :q): p ∧ q := And.intro hp hq
#check fun (hp :p)(hq :q)=> And.intro hp hq
example (h : p ∧ q): p := h.left
example (h : p ∧ q) : q := And.right h
example (h : p ∧  q): (q ∧ p) :=
  And.intro (h.right) (h.left)
variable (hp : p) (hq : q)
#check (⟨hp,hq⟩: p ∧ q)
#check (And.intro hp hq)

variable (ls : List Nat)
#check ls.length
#check List.length ls

-- constructions
section
variable (p q: Prop)
example (h : p ∧  q) : q ∧ p ∧ q:= And.intro (h.right) h
example (h : p ∧ q) : q ∧ p ∧ q := ⟨ h.right, h ⟩
end
end conjunction
namespace disjuction
variable (p q : Prop)
example (hp : p) : p ∨ q := Or.intro_left q hp
example (hq : q) : p ∨ q := Or.intro_right p hq
variable (p q r : Prop)
#check Or.elim -- (h: a∨ b) (left : a → c)(right : b → c):c
example (h : p ∨ q) : q ∨ p :=
  Or.elim h
    (fun hp : p =>
      show q ∨ p from Or.intro_right q hp)
    (fun hq : q =>
      show q ∨ p from Or.intro_left p hq)
example (h : p∨ q) : q ∨ p :=
  Or.elim h --  p ∨ q , p → q ∨ p , q → q ∨ p
  -- 第二个参数是引入的left还是right，第一个参数是剩下的
    (fun (hp : p) => Or.intro_right q hp)
    (fun (hq: q) => Or.intro_left p hq)
-- Or.intro_right _ 的简化版本
example (h : p ∨ q) : q ∨ p :=
  h.elim
    (fun (hp :p) => Or.inr hp)
    (fun (hq:q) => Or.inl hq)
-- Or has two constructors
end disjuction
namespace negation_falsity
variable (p q :Prop)
example (hpq : p → q) (hnq :¬ q): ¬ p :=
  fun (hp :p) =>
  show False from hnq (hpq hp)

   -- ¬ q → q : False
-- 为什么 hnq (hpq hp)是False？
example (hpq : p→ q) (hnq : False): ¬ p :=
  fun (hp :p) => hnq
-- 看不懂
example (hp: p) (hnp : ¬ p): q := hnp.elim hp--False.elim (hnp hp)
section
variable (p q :Prop) (hnq : ¬ q)(hp : p) (hq :q)(hnp : ¬ p) (hpq : p → q)
#check (hnp hp) -- False
#check (hpq hp) -- q
#check p → q -- Prop
end
-- 从相互矛盾的假设中推出任意事实
#check absurd
example (hnp : ¬ p)(hq : q) (hqp : q→ p) :r :=
  absurd (hqp hq) hnp
#check True.intro -- True
end negation_falsity
namespace LogicalEquivalence
-- p ∧ q ↔ q ∧ p
variable (p q : Prop)
section
variable (h1 : p → q) (h2 : q → p)
#check Iff.intro h1 h2 -- p ↔ q
#check Iff.mp (Iff.intro h1 h2) -- h1
#check Iff.mpr (Iff.intro h1 h2) -- h2
theorem and_swap : p ∧ q ↔ q ∧ p:=
  Iff.intro
  -- show q ∧ p from
  ( fun (h : p ∧ q) =>  -- show q ∧ p from
  And.intro h.right h.left)
  ( fun (h : q ∧ p) =>  show p ∧ q from
  ⟨ h.right, h.left ⟩)
end
#check and_swap
variable (h : p ∧ q)
example : q∧ p := Iff.mp (and_swap p q) h
end LogicalEquivalence

namespace intro_auxiliary
variable (p q : Prop)
example (h : p ∧ q) : q ∧ p :=
  have hp : p  := h.left;have hq : q := h.right
  show q ∧ p from ⟨hq, hp ⟩
example (h : p∧ q) : q ∧ p :=
  have hp : p := h.left
  suffices hq:q from And.intro hq hp
  show q from And.right h
end intro_auxiliary

namespace classical_logic
open Classical
variable (p : Prop)
#check Classical.em p -- p ∨ ¬ p

section
theorem dne {p : Prop} (h : ¬¬ p) :p:=
  Or.elim -- (h: p → q) (left: p → r) (right : q→ r) : r
  (Classical.em p) -- p ∨ ¬ p
  (fun hp : p => hp) -- p → p
  (fun hnp : ¬ p => absurd hnp h) -- ¬ p → p
end
-- (¬ ¬ p → p ) → (p∨ ¬ p)
section
#check byCases -- Classical.byCases {p q : Prop} (hpq : p → q) (hnpq : ¬p → q) : q
end
-- 通过案例证明
example (h : ¬ ¬ p) : p :=
  byCases
    (fun h1 : p => h1)
    (fun h1 : ¬ p =>show p from absurd h1 h)
-- 通过反证法证明
example (h : ¬ ¬ p) : p:=
  byContradiction
    (fun (h1 : ¬ p)=> show False from h h1)
example  (h: ¬ (p ∧ q)) : ¬ p ∨ ¬ q :=
  Or.elim
  (em p)  -- p ∨ ¬ p
   (fun hp : p =>  -- p → ¬ p ∨ ¬ q
      Or.inr
        (show ¬q from
          fun hq : q =>
          h (And.intro hp hq)))  -- False
         --  q → False
  (fun (h : ¬ p) => Or.inl h)        -- ¬ p → ¬ p ∨ ¬ q
end classical_logic
namespace exe0
variable (p  q r: Prop)
theorem dis (h:p ∧ (q ∨  r)) : (p ∧ q) ∨ (p ∧ r) :=
have hp :p := h.left
Or.elim h.right
(fun (hq : q) => Or.inl (And.intro hp hq)) -- q → (p ∧ q) ∨ (p ∧ r)
(fun (hr : r) => Or.inr (And.intro hp hr)) -- r → (p ∧ q) ∨ (p ∧ r)
theorem asso (h:(p ∧ q) ∨ (p ∧ r) ):p ∧ (q ∨  r) :=
Or.elim h
(fun (h1 : p ∧ q) => show p ∧ (q ∨  r) from  ⟨h1.left,Or.inl h1.right⟩) -- (p ∧ q) → p ∧ (q ∨  r)
(fun (h1 : p ∧ r) =>show  p ∧ (q ∨ r) from ⟨h1.left,Or.inr h1.right⟩ ) -- (p ∧ r) → p ∧ (q ∨  r)
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
Iff.intro (dis p q r ) (asso p q r)

variable (p q r : Prop)

-- commutativity of ∧ and ∨
example : p ∧ q ↔ q ∧ p :=
  Iff.intro
  (fun (h :p ∧ q)=> ⟨ h.right,h.left⟩ ) -- p ∧ q →  q ∧ p
  (fun (h :q ∧ p)=> ⟨ h.right,h.left⟩ ) -- q ∧ p → p ∧ q
example : p ∨ q ↔ q ∨ p :=
  Iff.intro
  (fun (h: p∨ q)=> show (q∨ p) from
    Or.elim h
      (fun (hp: p)=> Or.inr hp)
      (fun (hq: q)=>Or.inl hq))
  (fun (h: q ∨ p) => show (p ∨ q) from
    Or.elim h
      (show q → p ∨ q from
        (fun (hq : q) => Or.inr hq) )
      (show p → p ∨ q from
        fun (hp : p) => Or.inl hp
        )
  )
-- associativity of ∧ and ∨
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
Iff.intro
  (show (p ∧ q) ∧ r → p ∧ (q ∧ r) from
    fun (h1 : (p ∧ q) ∧ r) =>
      have hp : p := (h1.left).left
      have hq : q := (h1.left).right
      have hr : r := h1.right
      ⟨ hp, ⟨ hq,hr⟩ ⟩
  )
  (
    show p ∧ (q ∧ r) → (p ∧ q) ∧ r from
    fun (h1 : p ∧ (q ∧ r)) =>
      have hp : p := h1.left
      have hq : q := (h1.right).left
      have hr : r := h1.right.right
      ⟨ ⟨ hp,  hq⟩ ,hr ⟩
  )
example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) := sorry

-- distributivity
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := sorry
example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := sorry

-- other properties
example : (p → (q → r)) ↔ (p ∧ q → r) := sorry
example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) := sorry
example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := sorry
example : ¬p ∨ ¬q → ¬(p ∧ q) := sorry
example : ¬(p ∧ ¬p) := sorry
example : p ∧ ¬q → ¬(p → q) := sorry
example : ¬p → (p → q) := sorry
example : (¬p ∨ q) → (p → q) := sorry
example : p ∨ False ↔ p :=
  Iff.intro
  (fun (h: p∨ False) =>
    Or.elim h
    (fun (hp :p)=>hp)
    (False.elim)
  )
  (
    fun (hp :p)=> Or.inl hp
  )
example : p ∧ False ↔ False := sorry
example : (p → q) → (¬q → ¬p) := sorry
-- Prove ¬(p ↔ ¬p) without using classical logic.
#check (p ↔ ¬p)
example : ¬(p ↔ ¬p) := sorry

end exe0
namespace universal_quantifier
example (α : Type) (p q : α → Prop) : (∀ x : α ,  p x ∧ q x) → ∀ y: α , p y :=
  fun (h :∀ x :α,p x ∧ q x ) => (
    fun (y : α) => (h y).left
  )
example (α : Type)(p q : α → Prop): (∀ x : α , p x ∧ q x) → ∀ x : α , p x :=
  fun (h :∀ x : α , p x ∧ q x) =>
  (fun (z : α ) => show p z from (h z).left)
section
-- 证明传递性 r x y -> r y z -> r x z
variable (α : Type) (r : α → α → Prop)
variable (trans_r : ∀ {x y z}, r x y → r y z → r x z) -- 此处 x y z implicit，应该是可以根据后面的hypothesis推断出来
variable (a b c : α )
variable (hab : r a b) (hbc : r b c)
#check trans_r hab hbc
#check trans_r  --trans_r : r ?m.8785 ?m.8786 → r ?m.8786 ?m.8787 → r ?m.8785 ?m.8787 这个不会显示具体的类型
#check trans_r hab -- 也是显示不出来c的类型
end
section
variable (α : Type) (r : α → α → Prop)
variable (trans_r : ∀ x y z, r x y → r y z → r x z) -- 此处 x y z implicit，应该是可以根据后面的hypothesis推断出来
variable (a b c : α )
variable (hab : r a b) (hbc : r b c)
#check trans_r a b c hab hbc
#check trans_r  -- trans_r : ∀ (x y z : α), r x y → r y z → r x z
#check trans_r a b c hab -- trans_r a b c hab : r b c → r a c
end
section
variable (α : Type) (r : α → α → Prop)
variable (trans_r : ∀ {x y z}, r x y → r y z → r x z) -- 此处 x y z implicit，应该是可以根据后面的hypothesis推断出来
variable (refl_r : ∀ x , r x x)
variable (symm_r: ∀ {x y } , r x y → r y x)
example (a b c d : α )(hab : r a b)(hcb : r c b) (hcd : r c d) : r a d :=
  have hbc : r b c := symm_r hcb
  have hac : r a c := trans_r hab hbc
  trans_r hac hcd
  -- trans (trans_r hab (symm_r hcb)) hcd
end
end universal_quantifier
namespace equival
#check Eq.refl -- Eq.refl.{u_1} {α : Sort u_1} (a : α) : a = a
variable (α β : Type)
example (f :α → β )(a :α) : (fun x => f x) a = f a := Eq.refl (f a) -- Eq.refl _
example : 2+3 = 5 := Eq.refl _
#check Eq.subst --Eq.subst.{u} {α : Sort u} {motive : α → Prop} {a b : α} (h₁ : a = b) (h₂ : motive a) : motive b
example (α : Type) (a b :α ) (p : α → Prop)
  (h1 : a=b) (h2 : p a): p b:= h1 ▸ h2
#check congrArg  --congrArg.{u, v} {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β) (h : a₁ = a₂) : f a₁ = f a₂
#check congrFun --congrFun.{u, v} {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} (h : f = g) (a : α) : f a = g a
#check congr --congr.{u, v} {α : Sort u} {β : Sort v} {f₁ f₂ : α → β} {a₁ a₂ : α} (h₁ : f₁ = f₂) (h₂ : a₁ = a₂) : f₁ a₁ = f₂ a₂
example (a b : α) (f g : α → Prop)(h1 : a = b)(h2 : f =g) :f a = g a := congrFun h2 a
#check Nat.mul_add -- Nat.mul_add (n m k : Nat) : n * (m + k) = n * m + n * k
-- Nat.left_dstrib

#check Nat.right_distrib --(n + m) * k = n * k + m * k
-- 10:55/1/24
end equival

namespace Calculation_Proofs
variable (a b c d e: Nat)
variable (h1: a=b)
variable (h2 : b=c + 1)
variable (h3 : c = d)
variable (h4 : e = 1 + d)
theorem T (a b c d e: Nat)(h1: a= b)(h2 : b=c + 1)(h3 : c = d)(h4 : e = 1 + d): a = e :=
  calc a
    _ = b := h1
    _ = c+ 1 := h2
    _ = d + 1 := congrArg (fun (x)=> x+1) h3
    _ = 1 + d := Nat.add_comm d 1
    _ = e := Eq.symm h4
example : a = e:=
  calc a
    _ = d + 1 := by rw[h1 ,h2, h3]
    _ = 1 + d := by rw[Nat.add_comm]
    _ = e := by rw[h4]
example : a= e := by
  simp [h2 , h1 ,h3, Nat.add_comm, h4]

example (a b c d : Nat)(h1 : a = b)(h2 : b ≤ c)(h3 : c+1 < d) : a < d :=
  calc a
    _ = b := h1
    _ ≤ c := h2
    _ < c + 1 := Nat.lt_succ_self c
    _ < d := h3

-- extend the calc notation using new Trans instances
def divides (x y : Nat) : Prop :=
  ∃ k, k*x = y
#check divides
#check Exists.intro divides
section
variable {x y : Nat}
variable (k1 k2 : Nat) {p : Nat → Prop} (h : p k1)
-- Existential introduction. If a : α and h : p a, then ⟨a, h⟩ is a proof that ∃ x : α, p x
#check Exists.intro k1 h--Exists.intro.{u} {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p
#check And.intro

end
section
variable (k1 k2 : Nat) (h1 : (k1 * x = y))
-- ？？？？？？？the following small example demonstrates how to extend the calc notation using new Trans instances.
def divides_trans (h₁ : divides x y) (h₂ : divides y z) : divides x z :=
  -- 如何更换成Exists。intro???s
  let ⟨k₁, d₁⟩ := h₁ -- d1 : (k₁ * x = y) -- Exist.intro
  let ⟨k₂, d₂⟩ := h₂ -- d2 : (k₂ * y = z)
  -- k1 * x = y k2* y = z
  -- k2 * k1 * x *  = z

  ⟨ k₂ * k₁,
  show k₂ * k₁ * x = z from  by rw[Nat.mul_assoc,d₁,d₂]⟩
  --⟨k₁ * k₂, by rw [Nat.mul_comm k₁ k₂, Nat.mul_assoc, d₁, d₂]⟩
end


def divides_mul (x : Nat) (k : Nat) : divides x (k*x) :=
-- K * x  = k*x
  ⟨k , Eq.refl (k * x)⟩
  --⟨k, rfl⟩ -- rfl 是（Eq.refl _）的 隐式参数形式

instance : Trans divides divides divides where
  trans := divides_trans

example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) :=
  calc
    -- k * x = 2 * z
    divides x y     := h₁
    _ = z           := h₂
    divides _ (2*z) := divides_mul ..

infix:50 " ∣ " => divides


example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) :=
  calc
  -- 错误信息： ambiguous, possible interpretations
  -- x ∣ y : Prop
  -- x ∣ y : Prop
    x ∣ y   := h₁
    _ = z   := h₂
    _ ∣ 2*z := divides_mul ..


end Calculation_Proofs
namespace existential_Quantifier
section
example : ∃ x : Nat, x > 0 :=
  have h : 1 > 0 := Nat.zero_lt_succ 0
  ⟨ 1, h⟩
  -- Exists.intro 1 h

example (x : Nat) (h : x > 0) : ∃ y, y < x :=
  Exists.intro 0 h
example (x y z : Nat) (hxy : x < y) (hyz : y < z) : ∃ w, x < w ∧ w < z :=
  --Exists.intro y ( And.intro hxy hyz)
  ⟨ y, hxy,hyz⟩
end
section
variable (g : Nat → Nat → Nat)
variable (hg : g 0 0 = 0)
-- 请问variable的作用域是什么，为什么下面的不写到参数里面就报错未定义错误
theorem gex1 (hg : g 0 0 = 0) : ∃ x, g x x = x := ⟨0, hg⟩
theorem gex2 (hg : g 0 0 = 0): ∃ x, g x 0 = x := ⟨0, hg⟩
theorem gex3 (hg : g 0 0 = 0): ∃ x, g 0 0 = x := ⟨0, hg⟩
theorem gex4 (hg : g 0 0 = 0): ∃ x, g x x = 0 := ⟨0, hg⟩

set_option pp.explicit true  -- display implicit arguments
/-
 ∀ (g : Nat → Nat → Nat),
  @Eq Nat (g (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0)) →
    @Exists Nat fun x => @Eq Nat (g x x) x
-/
#print gex1--
/-
⊢ ∀ (g : Nat → Nat → Nat),
  @Eq Nat (g (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0)) →
    @Exists Nat fun x => @Eq Nat (g x (@OfNat.ofNat Nat 0 (instOfNatNat 0))) x
-/
#print gex2
/-∀ (g : Nat → Nat → Nat),
  @Eq Nat (g (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0)) →
    @Exists Nat fun x => @Eq Nat (g (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))) x
    -/
#print gex3
/-∀ (g : Nat → Nat → Nat),
  @Eq Nat (g (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0)) →
    @Exists Nat fun x => @Eq Nat (g x x) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
    -/
#print gex4
end
#check Exists.elim
-- Exists.elim.{u}
--{α : Sort u} {p : α → Prop} {b : Prop}
--(h₁ : ∃ x, p x) (h₂ : ∀ (a : α), p a → b) : b
section
variable (α : Type) (p q : α → Prop)
example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  Exists.elim h
  (fun (y)=> (fun (hy : p y ∧ q y )=>
  show ∃ x, q x ∧  p x from
   ⟨ y,hy.right ,hy.left⟩ ))

end
section
variable (α : Type)(p q : α → Prop)
example (h :∃ x : α , p x ∧ q x) : ∃ x , q x ∧ p x :=
  match h with |
    ⟨ (w: α) , (hw: p w ∧ q w)⟩ => ⟨ w,hw.right,hw.left⟩
example (h : ∃ x, p x ∧ q x ): ∃ x, q x ∧ p x:=
  match h with
  | ⟨ (w : α ),(hpw : p w),(hqw: q w)⟩=> ⟨ w,hqw,hpw⟩
end
example {α : Type}{p q : α → Prop}(x : α )(h : p x ∧ q x): q x ∧ p x:=
  match h with |
  ⟨ (hp: p x),(hq: q x)⟩ => ⟨ hq,hp⟩
-- match with |

-- let
example {α : Type}{p q : α → Prop} (h : ∃ x ,p x ∧ q x ): ∃ x , q x ∧ p x:=
  let ⟨ w, hpw, hqw⟩:= h
  ⟨ w,hqw,hpw⟩

section
def is_even (a : Nat) := ∃ b , a = 2 * b
theorem even_plus_even (h1 : is_even x)(h2 : is_even y) : is_even (x + y):=
  let ⟨ w1,h1w⟩:=h1 -- h1w = 2 * w1
  let ⟨ w2,h2w⟩ := h2 -- h2w = 2 * w2
  --x + y = 2 * (w1 + w2)
  -- ⟨ (w1+w2),
  -- show (x+ y = 2 * (w1 + w2)) from by
  -- rw[h1w,h2w,← Nat.mul_add]
  -- ⟩
  Exists.intro
  (w1 + w2)
  (show (x+ y = 2 * (w1 + w2)) from
  calc x + y
  _ = 2 * w1 + 2 * w2 := by rw[h1w, h2w]
  _ = 2 * (w1 + w2) := by rw[Nat.mul_add]
  )
example (h1 : is_even a) (h2 : is_even b) : is_even (a + b):=
match h1, h2 with |
  ⟨ w1,h1w⟩ ,⟨ w2,h2w⟩ => ⟨ (w1+w2),by rw [h1w,h2w,← Nat.mul_add]⟩
end
section
variable (f : Nat → Nat)
variable (h : ∀ x : Nat, f x ≤ f (x + 1))
example : f 0 ≤ f 3 :=
  have : f 0 ≤ f 1 := h 0
  have : f 0 ≤ f 2 := Nat.le_trans this (h 1)
  show f 0 ≤ f 3 from Nat.le_trans (by assumption) (h 2)
#check Nat.le_trans
example : f 0 ≥ f 1 → f 1 ≥ f 2 → f 0 = f 2 :=
   fun (p :(f 0 ≥ f 1)) (_ :(f 1 ≥ f 2))=>
    have :  f 0 ≥ f 2 :=
      Nat.le_trans ‹f 1 ≥ f 2 › ‹f 0 ≥ f 1 ›
    have :f 0 ≤ f 2 :=
      Nat.le_trans (h 0 ) (h 1)

    Nat.le_antisymm this ‹f 0 ≥ f 2 ›
end
section
--notation "‹" p "›" => show p by assumption
variable (α : Type) (p q : α → Prop)

example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
  -- forall_and
  Iff.intro
  (fun (h : ∀ x, p x ∧ q x)=>
    And.intro  (fun x => (h x).left) (fun x => (h x).right)
  )
  (fun h w =>
  let ⟨h₁, h₂⟩ := h
  And.intro (h₁ w) (h₂ w)
  )
   --⟨fun h =>
        --⟨fun x => (h x).1, fun x => (h x).2⟩,
   --fun ⟨h₁, h₂⟩ x => ⟨h₁ x, h₂ x⟩⟩

example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) :=
  fun (h: (∀ x, p x → q x )) (h1: (∀ x, p x)) (x)=> h x (h1 x)
example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x :=
  fun h =>
  show ∀ x, p x ∨ q x  from
  Or.elim h
  (show (∀ x, p x) → ∀ x, p x ∨ q x from
    fun hpx x=> Or.intro_left (q x) (hpx x)
  )
  (show (∀ x, q x) → ∀ x, p x ∨ q x from
    fun hqx x => Or.intro_right (p x) (hqx x)
  )



end

section
-- 理发师悖论理发师给所有不为自己刮胡子的人刮胡子
variable (men : Type) (barber : men)
variable  (shaves : men → men → Prop)

example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : false :=
sorry

end
namespace tactic_mode
-- 右结合
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p :=
  have :q ∧ p := And.intro hq hp
  And.intro hp this
example (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  case right => exact ⟨ hq, hp⟩
  case left => exact hp

section
-- tatic intro
example (p q r: Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  -- p ∧ (q ∨ r) → p ∧ q ∨ p ∧ r
  . intro h
    apply Or.elim (And.right h)
    · intro hq
      apply Or.intro_left
      apply And.intro (h.left) (hq)
    -- . intro hq
    --   apply Or.inl
    --   apply And.intro
    --   . exact And.left h
    --   . exact hq
    . intro hr
      apply Or.inr
      apply And.intro
      . exact And.left h
      . exact hr
  . intro h
    apply Or.elim h
    . intro hpq
      apply And.intro
      . exact And.left hpq
      . apply Or.inl
        exact And.right hpq
    . intro hpr
      apply And.intro
      . exact And.left hpr
      . apply Or.inr
        exact And.right hpr


  -- p ∧ q ∨ p ∧ r → p ∧ (q ∨ r)

end
section
example (α : Type) : α → α := by
  intro a
  exact a
end
section
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intro a b c h1 h2
  apply Eq.trans (Eq.symm h2) (h1)
end
section
example (α : Type) (p q : α → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro ⟨w, hpw, hqw⟩
  exact ⟨w, hqw, hpw⟩
end
section
example (α : Type) (p q : α → Prop) : (∃ x, p x ∨ q x) → ∃ x, q x ∨ p x := by
  intro
  | ⟨w, Or.inl h⟩ => exact ⟨w, Or.inr h⟩
  | ⟨w, Or.inr h⟩ => exact ⟨w, Or.inl h⟩

end
example (α : Type)(p q : α → Prop) : (∃ x, p x ∧  q x)→ ∃ x, q x ∧  p x :=
  fun (h : ∃ x, p x ∧  q x) =>
    match h with |
    ⟨w, hpw, hqw⟩ => ⟨ w, hqw,hpw⟩
    /- let ⟨w, hpw, hqw⟩ := h
    -- ⟨ w, hqw,hpw⟩ -/
example (x y z w : Nat) (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w := by
  apply Eq.trans h₁ -- 因为x = y → x = w 所以目标改成 y = w
  apply Eq.trans h₂ -- 目标换成z = w
  assumption   -- apply h₃


example (x y z w : Nat) (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w :=
   Eq.trans h₁ (Eq.trans h₂ h₃ )

section
variable (a b c : Nat) (h1 : a = b) (h2 : b = c)
#check Eq.trans h1
end
-- 这个不知道什么意思，之前认为by assumption和占位符的作用应该一致
example (x y z w : Nat) (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w := by
  apply Eq.trans
  assumption      -- solves x = ?b with h₁
  apply Eq.trans
  assumption      -- solves y = ?h₂.b with h₂
  assumption
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intros
  rename_i a b c h1 h2
  apply Eq.trans
  apply Eq.symm
  assumption
  assumption
example:  ∀ a b c : Nat, a = b → a = c → c = b := by unhygienic
  intros
  apply Eq.trans
  apply Eq.symm
  apply a_2
  apply a_1
example (y : Nat) : (fun x : Nat => 0) y = 0 :=
  by exact rfl
  -- rfl 也对
end
example (x : Nat) : x = x :=by
  revert x
  intro y
  rfl
example (x y : Nat) (h : x=y) : y=x :=by
  -- ⊢ y = x
  revert x y h -- ⊢ ∀ (x y : Nat), x = y → y = x
  intros
  apply Eq.symm
  assumption
example : 3 =3 :=by
  generalize 3 = x
  revert x
  intros y
  rfl
example : 2 + 3 = 5 :=by
  generalize h : 3 = x
  rw[← h]
example (p q : Prop) : p ∧ q → q ∧ p := by
  intros h
  match h with
  | And.intro left right => constructor<;> assumption

example (p q : Prop) : p ∨ q → q ∨ p :=by

  -- intros h
  -- cases h
  -- apply Or.inr
  -- assumption
  -- apply Or.inl
  -- assumption

  intro h
  cases h with
  -- p → q ∨ p
  | inl hp  => apply Or.inr hp
  | inr hq => apply Or.inl; exact hq

  -- match h with
  -- | Or.inl hp => apply Or.inr hp
  -- | Or.inr hq => apply Or.inl; exact hq

example (p : Prop): p ∨ p → p := by
  intro h
  cases h
  repeat assumption
example (p q : Nat → Prop) : (∃ x, p x) → ∃ x, p x ∨ q x := by
  intros h
  let ⟨ w ,hpw⟩  := h
  --apply Exists.intro w  (Or.inl hpw)
  exists w
  apply Or.inl hpw
/-case and constructor-/
example (p q : Nat → Prop) : (∃ x, p x) → ∃ x, p x ∨ q x := by
  intros h
  cases h with
  | intro w hpw => exists w ; apply Or.inl; exact hpw
example (p q : Nat → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intros h
  cases h with
  | intro w h1 =>
    cases h1 with
    | intro hpw hqw => exists w
def swap_sum : Sum α β → Sum β α := by
  intro p
  cases p
  . apply Sum.inr; assumption
  . apply Sum.inl; assumption
section
-- cases tactic also do a case distinction on a natural number
open Nat
example (P : Nat → Prop) (h₀ : P 0) (h₁ : ∀ n, P (succ n)) (m : Nat) : P m := by
  cases m
  case zero    => exact h₀
  case succ m' => exact h₁ m'
end
section
example (p q : Prop) : p ∧ ¬ p → q := by
  intro h
  cases h
  contradiction
end
example (h : False) : q := by
  contradiction

section
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  case mp => (
    intro h
    match h with
    | ⟨ hp, hqr⟩ => (
      cases hqr with
      | inl hq => apply Or.inl ; apply And.intro hp hq
      | inr hr => apply Or.inr ; apply And.intro hp hr
    )
  )
  case mpr => (
    intro h
    cases h with
    | inl hpq => apply And.intro hpq.left (Or.inl hpq.2)
    | inr hpr => apply And.intro hpr.1 (Or.inr hpr.2)
  )
-- “combine” `intro h` with `match h ...`
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    match h with
    -- 可以推断出来
    | And.intro _ (Or.inl _) => apply Or.inl (⟨by assumption ,by assumption⟩ )
    | And.intro hp (Or.inr hr) => apply Or.inr (⟨hp ,hr⟩ )
  . intro
    | Or.inl ⟨hp, hq⟩ => constructor; exact hp; apply Or.inl; exact hq
    | Or.inr ⟨hp, hr⟩ => constructor; exact hp; apply Or.inr; exact hr


end
end existential_Quantifier
namespace Tactics
namespace Structuring_Tactic_Proofs
-- term - tactic 混合
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) :=
by
  intro h
  exact
    let hp : p := h.left
    have hqr : q ∨ r := h.right
    show (p ∧ q) ∨ (p ∧ r) from
      match hqr with
      | Or.inl hq => Or.inl ⟨hp, hq⟩
      | Or.inr hr => Or.inr ⟨hp, hr⟩
      -- cases hqr with
      -- | inl hq => exact Or.inl ⟨hp, hq⟩
      -- | inr hr => exact Or.inr ⟨hp, hr⟩
section
  example (n : Nat) : n + 1 = Nat.succ n := by
    --show Nat.succ n  = Nat.succ n
    eq_refl
end
section
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro ⟨hp, hqr⟩
  show (p ∧ q) ∨ (p ∧ r)
  cases hqr with
  | inl hq =>
    have hpq : p ∧ q := And.intro hp hq
    apply Or.inl
    exact hpq
  | inr hr =>
    have hpr : p ∧ r := And.intro hp hr
    apply Or.inr
    exact hpr

end
end Structuring_Tactic_Proofs
namespace Tactic_Combinators
-- first
example (p q r : Prop) (hp : p) : p ∨ q ∨ r :=
  by
  {
    apply Or.inl
    assumption
  }
  --by repeat (first | apply Or.inl (by assumption) | apply Or.inr ; assumption)

section
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ ((p ∧ q) ∧ r) ∧ (q ∧ r ∧ p) := by

  repeat any_goals constructor
  all_goals assumption

example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor <;> (try constructor) <;> assumption
end

example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor
  case right => constructor ; all_goals assumption
  case left => focus (all_goals apply hp)


end Tactic_Combinators
namespace Rewrite
example (f : Nat → Nat) (k : Nat) (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0:=by
  rw [h₂]
  exact h₁
example (x y : Nat) (p : Nat → Prop) (q : Prop) (h : q → x = y)
        (h' : p y) (hq : q) : p x := by
        rw[h hq]
        assumption
example (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b, ← Nat.add_assoc]-- a + c + b = a + c + b
example (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm b]--a + (c + b) = a + (c + b)

example (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm _ b]--a + (b + c) = a + (b + c)


end Rewrite

namespace Using_the_Simplifier
example (x y z : Nat) (p : Nat → Prop) (h : p (x * y))
        : p ((x + 0) * (0 + y * 1 + z * 0)) := by
  simp at *; assumption
open List
example (xs : List Nat)
        -- a ++ b 是append的意思
        : reverse (xs ++ [1, 2, 3]) = [3, 2, 1] ++ reverse xs := by
  simp
example (x y z : Nat) (p : Nat → Prop)
        (h₁ : p (1 * x + y)) (h₂ : p (x * z * 1))
        : p (y + 0 + x) ∧ p (z * x) := by
  simp at * <;> constructor <;> try (simp [Nat.add_comm, Nat.mul_comm]) <;> assumption
example (xs ys : List α)
        : length (reverse (xs ++ ys)) = length xs + length ys := by
  simp [Nat.add_comm]
example (w x y z : Nat) (p : Nat → Prop)
        : x * y + (z * w) * x = x * w * z + y * x := by
  simp
  --rw [Nat.add_comm (x * y) (z * w * x),Nat.mul_comm x y, Nat.mul_comm x w,Nat.mul_assoc w, Nat.mul_comm x z,←  Nat.mul_assoc,Nat.mul_comm w z]


-- 报错simp made no progress
example (w x y z : Nat) (p : Nat → Prop)
        (h : p (x * y + z * w * x)) : p (x * w * z + y * x) := by
  simp; simp at h; assumption
example (u w x y z : Nat) (h₁ : x = y + z) (h₂ : w = u + x)
        : w = z + y + u := by
  simp [*, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

example (p q : Prop) (hp : p) : p ∧ q ↔ q := by
  simp [*] -- rewrite p ∧ q = q ,把p ∨ q to true

example (p q : Prop) (hp : p) : p ∨ q := by
  simp [*]

example (p q r : Prop) (hp : p) (hq : q) : p ∧ (q ∨ r) := by
  simp [*]
example (p q r : Prop) (hp : p) (hq : q) : p ∧ (q ∨ r) := by
  simp [*]
example (u w x x' y y' z : Nat) (p : Nat → Prop)
        (h₁ : x + 0 = x') (h₂ : y + 0 = y')
        : x + y + 0 = x' + y' := by
  simp at *
  simp [*]

end Using_the_Simplifier
namespace Extensible_Tactics
syntax "my_tac" : tactic
macro_rules
  | `(tactic| my_tac)=> `(tactic| assumption)
example (h : p) : p := by
  my_tac

-- extend `my_tac`
macro_rules
  | `(tactic| my_tac) => `(tactic|  rfl)

example (x : α ): x = x:=by my_tac

-- extend `my_tac`
macro_rules
  | `(tactic | my_tac) => `(tactic| apply And.intro <;>my_tac )
example (x : α) (h : p) : x = x ∧ p := by
  my_tac
-- split
section
def f (x y z: Nat): Nat :=
  match x , y ,z with
  | 0, _, _ => y
  | _, 0, _ => z
  | _, _, 0 => x
  | _, _, _ => 1
example (x y z : Nat) : x ≠ 0 → y ≠ 0 → z ≠ 0 → z = w → f x y w = 1 := by
  intros -- f x y w = 1
  simp [f]    /-(match x, y, w with
              | 0, x, x_1 => y
              | x, 0, x_1 => w
              | x_1, x_2, 0 => x
              | x, x_1, x_2 => 1) =
              1-/
  split ;repeat (first | contradiction| rfl)

  -- split <;> first | contradiction | rfl

  -- split
  -- case h_1 => contradiction
  -- case h_2 => contradiction
  -- case h_3 => contradiction
  -- case h_4 => rfl
end
section
def g (xs ys : List Nat) : Nat :=
  match xs, ys with
  | [a, b], _ => a+b+1
  | _, [b, c] => b+1
  | _, _      => 1

example (xs ys : List Nat) (h : g xs ys = 0) : False := by
  simp [g] at h; split at h <;> simp_arith at h

end

section
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
@[simp]theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp [reverse_mk_symm]



example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp [reverse_mk_symm] at h; assumption
section
example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p ((mk_symm ys).reverse ++ xs.reverse) := by
  simp [-reverse_mk_symm] at h; assumption

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p ((mk_symm ys).reverse ++ xs.reverse) := by
  simp only [List.reverse_append] at h; assumption
end
end
end Extensible_Tactics
end Tactics
namespace interact_with_lean
open Nat (succ zero gcd)
#check zero
#eval gcd 12 18
#check Nat.add 1 2
section
open Nat renaming mul → times, add → plus

end
def isPrefix (l₁ : List α )(l₂ : List α ): Prop:=
  ∃t, l₁  ++ t = l₂
@[simp] theorem List.isPrefix_self(as: List α ): isPrefix as as :=
  -- Exists.intro [] (show as ++ [] = as from
  --   List.append_nil as)
  ⟨ [], by simp⟩
section
def f (x: Nat) ⦃ y : Bool⦄ (z : Nat):Nat :=
  if y then x + z
  else x - z
#check f
#check f 7  --f 7 : ⦃y : Nat⦄ → Nat → Nat
#check f 7 3
#check @f 1  false 1
end
section
def f0 (x: Nat) {y : Bool} (z : Nat):Nat :=
  if y then x  + z
  else x - z
end
#check f0 7 -- Nat → Nat
#check f0 7 3
#check @f0 7 -- {y : Bool} → Nat → Nat
section
def reflexive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (a : α), r a a

def symmetric {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {a b : α}, r a b → r b a

def transitive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {a b c : α}, r a b → r b c → r a c

def euclidean {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {a b c : α}, r a b → r a c → r b c
theorem th1 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : euclidean r)
            : symmetric r :=
  fun {a b : α}=>
  fun (rab : r a b)=>
  euclr rab (reflr _)
-- Prop类型是布尔值，true or false
theorem th2 {α : Type u} {r : α → α → Prop}
            (symmr : symmetric r) (euclr : euclidean r)
            : transitive r :=
  fun {a b c : α}=>fun (rab : r a b) (rbc : r b c) =>
  euclr (symmr rab) rbc
#check th2 --th2.{u} {α : Type u} {r : α → α → Prop} (symmr : symmetric r) (euclr : euclidean r) : transitive r
#check th1 -- th1.{u} {α : Type u} {r : α → α → Prop} (reflr : reflexive r) (euclr : euclidean r) : symmetric r
#check @th2 --@th2 : ∀ {α : Type u_1} {r : α → α → Prop}, symmetric r → euclidean r → transitive r
#check @th1 -- ∀ {α : Type u_1} {r : α → α → Prop}, reflexive r → euclidean r → symmetric r
theorem th3 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : euclidean r)
            : transitive r :=
            -- r a b
            -- 要得到 r b a euclr a b ,a a
            -- r b c
            -- → r a c
    --fun {a b c : α }(rab : r a b)(rbc : r b c)=> euclr (euclr rab (reflr a)) (rbc)
  (th2 (th1 reflr euclr) @euclr)
  -- (th2 (th1 reflr euclr) euclr) x
#check @th1

variable {β : α → Prop}
 (t : {x : α }→ β x)
#check @t
#check id
#check id 1
#check id Nat
#check @id _ 1

variable  (reflr : reflexive r)
#check reflr -- reflr : reflexive r
#check (@reflr) -- reflr : reflexive r
variable  (euclr : euclidean r)
#check ( euclidean r) -- Prop
#check euclr  -- r ?m1 ?m2 → r ?m1 ?m3 → r ?m2 ?m3
#check (@euclr) --  euclidean r
-- {}
#check (th2 (th1 reflr euclr) @euclr)
 /-th2 (fun {a b} => th1 reflr fun {a b c} => euclr)
  euclr : (fun {a b} => r a b) → (fun {a b} => r a b) → fun {a b} => r a b
-/
#check (th2 (th1 reflr euclr) euclr)
/-th2 (fun {a b} => th1 reflr fun {a b c} => euclr) fun {a b c} =>
  euclr : (fun {a b} => r ?m.48455 ?m.48455) → (fun {a b} => r ?m.48455 ?m.48455) → fun {a b} => r ?m.48455 ?m.48455-/
#check (th2 (th1 @reflr @euclr) @euclr)
--th2 (fun {a b} => th1 reflr euclr) euclr : (fun {a b} => r a b) → (fun {a b} => r a b) → fun {a b} => r a b

--{{}}
#check (th2 (th1 reflr euclr) euclr) -- th2 (th1 reflr euclr) euclr : transitive r
-- 其他的都不变

end
section
variable (m n : Nat)
variable (i j : Int)
#check (m + i) --↑m + i : Int
#check Int.ofNat m -- Int

#print Eq.symm
#check Eq.symm
end
-- set_option pp.explicit true
-- set_option pp.universes true
-- set_option pp.notation false
#check 2
#check 2 + 2 = 4
#reduce (fun x => x + 2) = (fun x => x + 3)
#check (fun x => x + 1) 1
section
--set_option autoImplicit false
def compose (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)

#check @compose
-- {β : Sort u_1} → {γ : Sort u_2} → {α : Sort u_3} → (β → γ) → (α → β) → α → γ

end
section
def sugar_f (x y  z:Nat):= x+y+z
#check (sugar_f · 1 ·)
#check (Prod.mk · (· + 1)) --fun x => (x, fun x => x + 1) : ?m.49894 → ?m.49894 × (Nat → Nat)
end
section
def sum (xs : List Nat):=
  xs.foldl (init :=0) (· + ·)
#eval sum [1, 2 ,3 ,4]
-- λ (x: Nat) => x + 1
variable (ρ : Type) (m : Type → Type) [Monad m]
instance : Monad (ReaderT ρ m )   where
  pure := ReaderT.pure --{ρ : Type u} {m : Type u → Type v} [Monad m] {α : Type u} (a : α) : ReaderT ρ m α
  bind := ReaderT.bind

def id1 : {α : Type} → α → α :=
  fun (x )  => x


def listId : List ({α : Type} → α → α) :=
  (fun x => x) :: [] -- 左边是α 右边是List α ,整体表示以α 开头，List α 剩余部分的链表List ({α : Type} → α → α)

-- In this example, implicit lambda introduction has been disabled because
-- we use `@` before `fun`
def id2 : {α : Type} → α → α :=
  @fun α (x : α) => @id1 α  x

-- In this example, implicit lambda introduction has been disabled
-- because we used the binder annotation `{...}`
def id5 : {α : Type} → α → α :=
  fun {α} x => id1 x
end
example (f : Nat → Nat) (a b c : Nat) : f (a + b + c) = f (a + (b + c)) :=
  congrArg f (Nat.add_assoc ..)
inductive Term where
  | var    (name : String)
  | num    (val : Nat)
  | app    (fn : Term) (arg : Term)
  | lambda (name : String) (type : Term) (body : Term)

def getBinderName : Term → Option String
  | Term.lambda (name := n) _ _ => some n
  | _ => none

def getBinderType : Term → Option Term
  | Term.lambda (type := t) .. => some t
  | _ => none

end interact_with_lean
namespace InductiveAndStructure
inductive Weekday where
  | sunday
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
  deriving Repr -- 让Lean生成将Weekday objects 转换成 text的函数
#check Weekday.rec -- elimination priciple
namespace Weekday
def next (d : Weekday) : Weekday :=
  match d with
  | sunday    => monday
  | monday    => tuesday
  | tuesday   => wednesday
  | wednesday => thursday
  | thursday  => friday
  | friday    => saturday
  | saturday  => sunday

def previous (d : Weekday) : Weekday :=
  match d with
  | sunday    => saturday
  | monday    => sunday
  | tuesday   => monday
  | wednesday => tuesday
  | thursday  => wednesday
  | friday    => thursday
  | saturday  => friday

#eval next (next tuesday)      -- Weekday.thursday
#eval next (previous tuesday)  -- Weekday.tuesday
def next_previous (d: Weekday) : next (previous d)=d :=by
  cases d <;> rfl
example : next (previous tuesday) = tuesday :=
  rfl

end Weekday
open Weekday
#eval monday
def numberOfDay (d : Weekday) : Nat :=
  match d with
  | sunday    => 1
  | monday    => 2
  | tuesday   => 3
  | wednesday => 4
  | thursday  => 5
  | friday    => 6
  | saturday  => 7


#eval numberOfDay Weekday.sunday  -- 1
#eval numberOfDay Weekday.monday  -- 2
#eval numberOfDay Weekday.tuesday -- 3

#print numberOfDay
-- ... numberOfDay.match_1
-- 这个不对#print numberOfDay.match_1
-- ... Weekday.casesOn ...
#print Weekday.casesOn
-- ... Weekday.rec ...
#check @Weekday.rec
#eval numberOfDay Weekday.tuesday


namespace Hidden
inductive Bool where
| false
| true
end Hidden
def or (a b : Bool): Bool :=
match a ,b with
| true, _ => true
| _, true => true
| _, _ => false
#eval or false false
def not (a :Bool):Bool :=
match a with
| true => false
|false => true
namespace constructorswitharguments
inductive Prod (α : Type u)(β : Type v)
| mk  (a :α) (b :β)   : Prod α β
-- mk : α → β → Prod α β
inductive Sum (α : Type u)(β : Type v)
| inl : α → Sum α β
| inr : β → Sum  α  β
def sum_ex (s: Sum Nat Nat): Nat :=
  Sum.casesOn (t := s) (inl := fun α => α * 2) (inr := fun β  => β  *2 +1)

#check Sum.inl 2
#eval sum_ex (Sum.inl 2) --4
#eval sum_ex (Sum.inr 2) -- r
#check Prod.mk 1 2

def fst {α : Type u}{β : Type v}( p : Prod α β ): α :=
  match p with
  | Prod.mk a b => a

namespace structure_Type
structure Prod where
  mk :: (fst : α)(snd : β)

structure Color where
  (red : Nat)(green : Nat)(blue : Nat) -- 不用()用换行也行
  deriving Repr
#check Sigma.mk
def purple := Color.mk 225 0 0
#check Color.mk 1 2 3 -- {red :=1, green :=2, blue :=3}
#eval Color.red purple
-- Define a type for partial functions from α to β

/-
As exercises,不知道怎么写一个组合函数！！！
we encourage you to develop a notion of composition for partial functions from α to β and β to γ,
and show that it behaves as expected. We also encourage you to show that Bool and Nat are inhabited,
that the product of two inhabited types is inhabited,
 and that the type of functions to an inhabited type is inhabited.
-/
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat  -- 这里面的succ应该是和zero一样已知的加一,不知道从哪里来的
  deriving Repr
def add (a   b : Nat): Nat :=
  match a with
  | Nat.zero => b
  | Nat.succ a' => Nat.succ (add a' b)
#check @Nat.rec/-⊢ {motive : Nat → Sort u_1} → motive Nat.zero → ((a : Nat) → motive a → motive a.succ) → (t : Nat) → motive t
-/

#check Nat.succ
namespace Hidden
open Nat



end Hidden
#eval add (Nat.succ (Nat.succ Nat.zero)) (Nat.succ Nat.zero)
#check Subtype --{α : Sort u} → (α → Prop) → Sort (max 1 u)
end structure_Type
#check Prod Bool Nat
end constructorswitharguments
end InductiveAndStructure
open Nat
theorem zero_add (n : Nat) : 0 + n = n :=
sorry

theorem add_comm (m n : Nat) : m + n = n + m :=
  Nat.recOn (motive := fun x => m + x = x + m) n
   (show m + 0 = 0 + m by rw [Nat.zero_add, Nat.add_zero])
   (fun (n : Nat) (ih : m + n = n + m) =>
    show m + succ n = succ n + m from
    calc m + succ n
      _ = succ (m + n) := rfl
      _ = succ (n + m) := by rw [ih]
      _ = succ n + m := sorry
      )
namespace Hidden
inductive List (α : Type u) where
| nil  : List α
| cons : α → List α → List α
namespace List
def append (as bs : List α) : List α :=
 match as with
 | nil       => bs
 | cons a as => cons a (append as bs)
def append2 (as bs : List α ): List α :=
  match as with
  | nil => bs
  | cons a bs => cons a (append as bs)
theorem nil_append (as : List α) : append nil as = as :=
 rfl
theorem cons_append (a : α) (as bs : List α)
                    : append (cons a as) bs = cons a (append as bs) :=
 rfl

theorem append_nil (as : List α) : append as nil = as :=by
  --rw[append nil as]
  sorry






theorem append_assoc (as bs cs : List α)
        : append (append as bs) cs = append as (append bs cs) :=
  sorry
end List

inductive Foo where
  | bar1 : Nat → Nat → Foo
  | bar2 : Nat → Nat → Nat → Foo
def silly (x : Foo) : Nat := by
  cases x with
  | bar2 c d e => exact d
  | bar1 a b => exact b

open Nat
--不懂 Notice that the expression m + 3 * k is erased by generalize; all that matters is whether it is of the form 0 or succ a. This form of cases will not revert any hypotheses that also mention the expression in the equation (in this case, m + 3 * k). If such a term appears in a hypothesis and you want to generalize over that as well, you need to revert it explicitly.
example (p : Nat → Prop) (hz : p 0) (hs : ∀ n, p (succ n)) (m k : Nat)
        : p (m + 3 * k) := by
  cases (m + 3 * k)
  case zero => apply hz
  case succ n => apply hs
open Classical
#check Nat.sub_self

example (m n : Nat) : m - n = 0 ∨ m ≠ n :=
by
  cases Decidable.em (m = n) with
  | inl heq => rw [heq]; apply Or.inl; exact Nat.sub_self n
  | inr hne => apply Or.inr; exact hne



end Hidden
-- 上边的那一个章节不懂很多

namespace InductionAndRecursion
namespace patternMatching
-- for definition
def swap : α × β → β × α
  | (a , b) => (b , a)
def foo : Nat × Nat → Nat
  | (m ,n) => m + n
def bar : Option Nat → Nat
  | some n => n + 1
  | none => 0

-- for carry out a proof by cases
def not : Bool → Bool
  | true => false
  | false => true
theorem  not_not : ∀ (b : Bool), not (not b)= b
  |true => rfl
  |false => rfl

-- destruct inductively defined proposition
example (p q : Prop) : p ∧ q → q ∧ p
  | ⟨ hp,hq⟩ => ⟨ hq,hp⟩
example (p q : Prop): p ∨ q → q ∨ p
  | Or.inl hp => Or.inr hp
  | Or.inr hq => Or.inl hq
-- provide a compact way of unpacking hypotheses that make use of logical connectives

def sub2 : Nat → Nat
  | zero => 0
  | succ zero => 0
  | succ (x + 1)=> x
#check sub2.match_1 -- 这里面写出了sub2的完整定义
#check sub2 -- Nat →  Nat

def sub2' : Nat → Nat :=
  fun x =>
  match x with
  | zero => 0
  | 1 => 0
  | x + 2 => x
#eval sub2 3
example (p q : α → Prop)
        : (∃ x, p x ∨ q x) → (∃ x, p x) ∨ (∃ x, q x)
  | Exists.intro x (Or.inl px) => Or.inl (Exists.intro x px)
  | Exists.intro x (Or.inr qx) => Or.inr (Exists.intro x qx)

def foo2 : Nat × Nat → Nat
  | (0, n)     => 0
  | (m+1, 0)   => 1
  | (m+1, n+1) => 2
def and : Bool → Bool → Bool
  | true, a=> a
  | false , _ => false
def wild_p : Nat → Nat → Nat
  | 0, _ => 0 -- `_`当通配符
  | _ ,0 => 1
  | _ , _  => default
end patternMatching
namespace WildcardsAndOverlappingPatterns
-- Option
def f2 : Nat → Nat → Option Nat
  | 0 , _ => some 1
  | _ , 0 => some 2
  | _ , _ => none -- the "incomplete" case
def bar : Nat → List Nat → Bool → Nat
  | 0,   _,      false => 0
  | 0,   b :: _, _     => b
  | 0,   [],     true  => 7
  | a+1, [],     false => a
  | a+1, [],     true  => a + 1
  | a+1, b :: _, _     => a + b
def foo : Char → Nat
  | 'A' => 1
  | 'B' => 2
  | _   => 3

#print foo.match_1

end WildcardsAndOverlappingPatterns
namespace StructuralRecursionAndInduction
open Nat
def add : Nat → Nat → Nat
  | m , zero => m
  | m , succ n=> succ (add m n)
theorem add_zero (m : Nat): add m zero = m := rfl
theorem add_succ (m n : Nat) : add m (succ n) = succ (add m n ):= rfl
theorem zero_add : ∀ n, add zero n = n
  | zero => by simp [add]
  | succ n => by rw[add, zero_add]
-- 要证明 add zero (succ n) = succ n  =>
--f :=succ x = x + 1;
-- h:=  add zero n = n 结果 succ (add zero n)  = succ n
def fib : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => fib n + fib (n +1)

def fibFast (n : Nat) : Nat :=
  (loop n).2
where
  loop : Nat → Nat × Nat
    | 0   => (0, 1)
    | n+1 => let p := loop n; (p.2, p.1 + p.2)

def fibFast' (n : Nat): Nat:=
  let rec loop : Nat → Nat × Nat
    | 0 => (0,1)
    | n + 1 => let p := loop n; (p.2, p.2 + p.1)
  (loop n).2
#eval fibFast 100

variable (C : Nat → Type u)

#check (@Nat.below C : Nat → Type u) --Nat.below : Nat → Type u

#reduce @Nat.below C (3 : Nat)  -- Nat.below 3

#check (@Nat.brecOn C : (n : Nat) → ((n : Nat) → @Nat.below C n → C n) → C n) -- Nat.brecOn : (t : Nat) → ((t : Nat) → Nat.below t → C t) → C t

#check Nat.brecOn
-- 不懂！ 这里面的`::`是什么语法
def append : List α → List α → List α
  | [] , bs => bs
  | a :: as , bs => a :: append as bs
end StructuralRecursionAndInduction
namespace LocalRecurisiveDeclarations
-- `let rec`
def replicate (n : Nat)(a : α ): List α :=
  let rec loop : Nat → List α → List α
    | 0 , as => as
    | n+1 , as => loop n (a :: as)
  loop n []
#eval (replicate 2 1)
end LocalRecurisiveDeclarations
end InductionAndRecursion
