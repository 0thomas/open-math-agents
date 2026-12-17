import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Finset.Sort

/-!
# Matryoshka sets with and without choice

Source: https://mathoverflow.net/questions/397131 (Dominic van der Zypen)
Credit: @Cameron-Lyons

Both answers are negative, relative to consistency of ZF.

We give the arguments for the two symmetric interpretations. Mat₁ and
Mat₂ use actual nested sequences and internal function graphs. The
ambient metatheory has choice. Only relations in the interpretation
can witness the required comparisons.

The accompanying proof constructs the pure ZF interpretations by
set forcing. It uses the monoid extension and symmetric model results
of OpenAI, The Partition Principle does not imply Choice (2026).
The negative answer about Choice also follows from the finite basis
result of F. Cançado (2026). See the proof for references and the
precise division between the formal arguments and forcing inputs.
-/

namespace OMA.S_mo_397131

abbrev Rel (A : Type) := A → A → Prop

/-- Index an arbitrary collection of sets and maps of the inner model by
their external elements. Apply this at any rank large enough for the
sets of elements being compared. The maps and sequences may have higher
rank. No closure under arbitrary external countable unions is assumed. -/
structure World (A : Type) where
  series : (ℕ → Set A) → Prop
  graph : Rel A → Prop
  table : Rel ℕ → Prop
  real : (ℕ → ℕ) → Prop

variable {A : Type}

def Nested (X : ℕ → Set A) : Prop := ∀ n, X (n+1) ⊆ X n
def Core (X : ℕ → Set A) (x : A) : Prop := ∀ n, x ∈ X n
def Moving (X : ℕ → Set A) (x : A) : Prop := x ∈ X 0 ∧ ¬Core X x

def MapOn (S T : Set A) (R : Rel A) : Prop :=
  (∀ ⦃x y⦄, R x y → x ∈ S ∧ y ∈ T) ∧
  (∀ ⦃x⦄, x ∈ S → ∃ y, R x y) ∧
  ∀ ⦃x y z⦄, R x y → R x z → y = z

def Sep (R : Rel A) := ∀ ⦃x y z⦄, R x z → R y z → x = y
def Onto (T : Set A) (R : Rel A) := ∀ ⦃y⦄, y ∈ T → ∃ x, R x y

def Inj (M : World A) (S T : Set A) :=
  ∃ R, M.graph R ∧ MapOn S T R ∧ Sep R

def Surj (M : World A) (S T : Set A) :=
  ∃ R, M.graph R ∧ MapOn S T R ∧ Onto T R

def Mat₁ (M : World A) :=
  ∃ X, M.series X ∧ Nested X ∧ ∀ n, ¬ Inj M (X n) (X (n+1))

def Mat₂ (M : World A) :=
  ∃ X, M.series X ∧ Nested X ∧ ∀ n, ¬ Surj M (X (n+1)) (X n)

/-- Well-ordering formulation. Constant series include all individual sets.
An internal well-order is absolute by its isomorphism with an ordinal. -/
def Choice (M : World A) :=
  ∀ X, M.series X → ∃ R, M.graph R ∧
    ∀ S : Set A, S ⊆ X 0 → S.Nonempty → ∃! x, x ∈ S ∧ ∀ y ∈ S, x = y ∨ R x y

def back (R : Rel A) (S : Set A) (a : A) (y x : A) :=
  R x y ∨ (y ∈ S ∧ (¬∃ z, R z y) ∧ x = a)

/-- Least permitted natural number above a given lower bound. -/
def First (P : Rel ℕ) (i b j : ℕ) :=
  b ≤ j ∧ P i j ∧ ∀ l, b ≤ l → P i l → j ≤ l

def Search (P : Rel ℕ) (f : ℕ → ℕ) :=
  First P 0 0 (f 0) ∧ ∀ i, First P (i+1) (f i+1) (f (i+1))

/-- Closure used from ZF. The search clause is just recursion on natural
numbers with an internal relation. The converse of a relation is filled
in with one fixed value where it was undefined. -/
structure Closed (M : World A) : Prop where
  empty : M.graph (fun _ _ => False)
  reverse : ∀ {X}, M.series X → ∀ n, ∀ {R}, M.graph R → ∀ a, a ∈ X n →
    M.graph (back R (X (n+1)) a)
  search : ∀ {P f}, M.table P → Search P f → M.real f

/-- Blocks are grouped in rows. A row specifies a difference level, a
finite word over a finite alphabet, and an ordinal multiplicity. The sort
can be encoded by a distinguished initial letter. -/
structure Rows where
  k : ℕ
  level : ℕ → ℕ
  word : ℕ → List (Fin k)
  copies : ℕ → Ordinal.{0}

def Below (D : Rows) (i j : ℕ) :=
  List.SublistForall₂ Eq (D.word i) (D.word j) ∧ D.copies i ≤ D.copies j

def Table (D : Rows) (N : ℕ) (i j : ℕ) : Prop :=
  N ≤ D.level i → D.level i < D.level j ∧ Below D i j

/-- The relation of a uniform family of partial projections between blocks
in the two rows, written with the smaller target first. For each pair of
comparable rows and each initial copy index, retain the same copy index
and the indicated subword of coordinates. -/
structure Pieces (A : Type) extends Rows where
  row : A → ℕ
  edge : A → A → Prop

def Patch (X : ℕ → Set A) (D : Pieces A) (f : ℕ → ℕ) (N : ℕ) (x y : A) :=
  (Core X x ∧ x = y) ∨
  (Moving X x ∧ N ≤ D.level (D.row x) ∧ Moving X y ∧
    f (D.row x) = D.row y ∧ D.edge x y)

/-- Uniform presentation data. Pointwise conditions compare just two
rows. The last clause is separation for a uniformly indexed family of
graphs reindexed by any internal sequence of natural numbers. -/
structure Layout (M : World A) (X : ℕ → Set A) (D : Pieces A) : Prop where
  level : ∀ {x}, Moving X x → ∀ n, x ∈ X n ↔ n ≤ D.level (D.row x)
  reach : ∀ {x}, Moving X x → ∀ j, Below D.toRows (D.row x) j →
    ∃ y, Moving X y ∧ D.row y = j ∧ D.edge x y
  project : ∀ {x z y}, Moving X x → Moving X z → Moving X y →
    D.row x = D.row z → D.edge x y → D.edge z y → x = z
  comparisons : ∀ N, M.table (Table D.toRows N)
  uniform : ∀ f, M.real f → ∀ N, M.graph (Patch X D f N)

def Exact (X : ℕ → Set A) (D : Pieces A) :=
  ∀ ⦃x y z⦄, Moving X x → Moving X y → Moving X z →
    D.row y = D.row z → D.edge x y → D.edge x z → y = z

def Decomposes (M : World A) :=
  ∀ X, M.series X → Nested X → ∃ D, Layout M X D

def RigidBlocks (M : World A) :=
  ∀ X, M.series X → Nested X → ∃ D, Layout M X D ∧ Exact X D

/-- The finite subsets of the ordered colors. We identify their underlying
external index set with ℚ. Only the finite movement property is needed. -/
def tails (b : Finset ℚ ↪ A) (n : ℕ) : Set A :=
  {x | ∃ s, n ≤ s.card ∧ b s = x}

structure Colors (M : World A) (b : Finset ℚ ↪ A) : Prop where
  family : M.series (tails b)
  support : ∀ R, M.graph R → ∃ E : Finset ℚ, ∀ F : Finset ℚ, ∀ i, i ∉ E → i ∉ F →
    ∃ π : Equiv.Perm ℚ, π i ≠ i ∧ (∀ j ∈ E, π j = j) ∧ (∀ j ∈ F, π j = j) ∧
      ∀ s t : Finset ℚ, R (b s) (b t) →
        R (b (s.map π.toEmbedding)) (b (t.map π.toEmbedding))

end OMA.S_mo_397131


namespace OMA.S_mo_397131

/-! Local presentations. A vertex is a diagram in the filter, and an
entry pairs an actual value with its template coordinates. Row and copy
refer to one term in the wellordered sum of blocks. -/

variable {A : Type}

structure Display (A : Type) extends Rows where
  V : Type
  B : Type
  row : A → ℕ
  copy : A → Ordinal.{0}
  block : ℕ → Set B
  entry : V → A → B → Prop
  drop : ℕ → ℕ → B → B → Prop

def Display.link (D : Display A) (x y : A) :=
  D.copy x = D.copy y ∧ ∃ v w a b, D.entry v x a ∧ D.entry w y b ∧
    D.drop (D.row x) (D.row y) a b

def Display.pieces (D : Display A) : Pieces A :=
  ⟨D.toRows, D.row, D.link⟩

/-- Conditions on one display. The formula for membership in a level
means that a point outside the core occurs up to and including the
level of its row. The graph of all drops has the rows' shorter
entries as its first arguments. -/
structure Charts (X : ℕ → Set A) (D : Display A) : Prop where
  level : ∀ {x}, Moving X x → ∀ n, x ∈ X n ↔ n ≤ D.level (D.row x)
  cover : ∀ {x}, Moving X x → ∃ v a, D.entry v x a
  sound : ∀ {v x a}, D.entry v x a →
    Moving X x ∧ D.copy x < D.copies (D.row x) ∧ a ∈ D.block (D.row x)
  onto : ∀ i ξ, ξ < D.copies i → ∀ a ∈ D.block i,
    ∃ v x, D.row x = i ∧ D.copy x = ξ ∧ D.entry v x a
  joint : ∀ v w, ∃ u, (∀ x a, D.entry v x a → D.entry u x a) ∧
    (∀ x a, D.entry w x a → D.entry u x a)
  unique : ∀ {v x a b}, D.entry v x a → D.entry v x b → a = b
  faithful : ∀ {v x y a}, D.entry v x a → D.entry v y a →
    D.row x = D.row y → D.copy x = D.copy y → x = y
  extend : ∀ i j, 0 < D.copies i → Below D.toRows i j →
    ∀ a ∈ D.block i, ∃ b ∈ D.block j, D.drop i j a b
  deterministic : ∀ {i j a b c}, D.drop i j a c → D.drop i j b c → a = b

/-- Uniformity of the decomposition under reindexing by an internal real. -/
structure Indexed (M : World A) (X : ℕ → Set A) (D : Display A) : Prop where
  comparisons : ∀ N, M.table (Table D.toRows N)
  uniform : ∀ f, M.real f → ∀ N, M.graph (Patch X D.pieces f N)

def SingletonLifts (D : Display A) :=
  ∀ ⦃i j a b c⦄, D.drop i j a b → D.drop i j a c → b = c

def HasCharts (M : World A) :=
  ∀ X, M.series X → Nested X → ∃ D, Charts X D ∧ Indexed M X D

def HasRigidCharts (M : World A) :=
  ∀ X, M.series X → Nested X → ∃ D, Charts X D ∧ Indexed M X D ∧ SingletonLifts D

/-! Typed presentations of the diagram monoid. The relations are
between nonempty parallel paths. We may therefore compute joins in
the underlying untyped monoid and retain all the color data. -/

structure Letter where
  source : ℕ
  target : ℕ
  inc : Fin target ↪o Fin source

abbrev Word := List Letter

def Path (s : ℕ) : Word → ℕ → Prop
  | [], t => s = t
  | a::l, t => s = a.source ∧ Path a.target l t

def keep (s : ℕ) : Word → Word
  | [] => []
  | a::l => if s = a.source then a :: keep a.target l else []

inductive Rewrite (rules : Rel Word) : Word → Word → Prop
  | basic (l r a b : Word) (h : rules a b) : Rewrite rules (l ++ a ++ r) (l ++ b ++ r)
  | refl (a : Word) : Rewrite rules a a
  | symm {a b} : Rewrite rules a b → Rewrite rules b a
  | trans {a b c} : Rewrite rules a b → Rewrite rules b c → Rewrite rules a c

def Parallel (rules : Rel Word) :=
  ∀ ⦃a b⦄, rules a b → a ≠ [] ∧ b ≠ [] ∧ ∃ s t, Path s a t ∧ Path s b t

def RetainTypes :=
  ∀ rules, Parallel rules →
    (∀ a b, Rewrite rules a b → ∀ s, Rewrite rules (keep s a) (keep s b)) ∧
    (∀ a b, Rewrite rules a b → ∀ s t, Path s a t → Path s b t) ∧
    ∀ s t u a b x y, Path s a t → Path s b u → Rewrite rules (a ++ x) (b ++ y) →
      ∃ x' y' k, Path t x' k ∧ Path u y' k ∧ Rewrite rules (a ++ x') (b ++ y')

/-! Fiber calculations for the colored diagrams. Availability is an
ideal of divisors of the position of the base. A copy which cannot
descend to the old base is available exactly on the prescribed ideal.
-/

def Ideal {I : Type} [SemilatticeSup I] (U : Set I) :=
  (∀ {i j}, i ≤ j → j ∈ U → i ∈ U) ∧ (∀ {i j}, i ∈ U → j ∈ U → i ⊔ j ∈ U)

def Recover :=
  ∀ (I : Type) [SemilatticeSup I] (J K : Set I) (n : I),
    Ideal J → Ideal K → n ∈ J → n ∈ K →
    (∀ i, n ≤ i → (i ∈ J ↔ i ∈ K)) → J = K

/-- A family of probe copies of the same value. A test on supports
is monotone. Availability on two supports descends to their intersection.
C denotes colors, S denotes the underlying index ranges. -/
structure Probes (I K S C X : Type) where
  root : Set S
  pos : I → Set S
  colors : I → Set C
  copy : K → Set S
  keepColors : Set C
  U : Set I
  value : K → X
  avail : X → Set S → Set C → Prop

structure Independent {I K S C X : Type} (P : Probes I K S C X) : Prop where
  monotone : ∀ {x s c t d}, P.avail x s c → s ⊆ t → c ⊆ d → P.avail x t d
  descent : ∀ {x s c t d}, P.avail x s c → P.avail x t d → P.avail x (s ∩ t) (c ∩ d)
  present : ∀ k, P.avail (P.value k) (P.copy k) P.keepColors
  absent : ∀ k, ¬ P.avail (P.value k) P.root P.keepColors
  separate : ∀ k l, k ≠ l → P.copy k ∩ P.copy l ⊆ P.root
  inside : ∀ i ∈ P.U, ∀ k, P.copy k ⊆ P.pos i
  outside : ∀ i ∉ P.U, ∀ k, P.copy k ∩ P.pos i ⊆ P.root

def ExactFibers :=
  ∀ (I K S C X : Type) (P : Probes I K S C X), Independent P →
    Function.Injective P.value ∧ ∀ k i,
      (P.avail (P.value k) (P.pos i) (P.keepColors ∪ P.colors i) ↔ i ∈ P.U)

end OMA.S_mo_397131

namespace OMA.S_mo_397131

/-- Moving a preliminary enumeration across Cohen generics. The pattern
is constant precisely on cosets of the subgroup already handled.
Its values lie in a ground well-order. -/
def Covariant :=
  ∀ (G F J Z : Type) [Group G] [MulAction G F] [MulAction G J] [MulAction G Z]
    (K : Set G) (fiber : F → Set Z) (enum : F → J → Z)
    (pattern : F → G → Ordinal.{0}),
    (∀ f, Function.Injective (enum f) ∧ Set.range (enum f) = fiber f) →
    (∀ (g : G) f x, x ∈ fiber f ↔ g • x ∈ fiber (g • f)) →
    (∀ g ∈ K, ∀ f j, enum (g • f) (g • j) = g • enum f j) →
    (∀ f g h, pattern f g = pattern f h → g⁻¹ * h ∈ K) →
    (∀ (s : G) f g, pattern (s • f) (s*g) = pattern f g) →
    ∃ e : F → J → Z,
      (∀ f, Function.Injective (e f) ∧ Set.range (e f) = fiber f) ∧
      ∀ (s : G) f j, e (s • f) (s • j) = s • e f j

abbrev Family := Finset ℚ
abbrev Perm := ℚ ≃o ℚ

def moves (g : Perm) (x : Family) : Family := x.map g.toEquiv.toEmbedding

def Holds (E : Family) (g : Perm) : Prop := ∀ i ∈ E, g i = i

/-- Concrete interpretation on the finite subsets of a homogeneous dense
order. This tests the conditions simultaneously in the ordered-atom
calculation. The extension to all ranks uses the pure-set argument. -/
def ordered : World Family where
  series X := ∃ E, ∀ g, Holds E g → ∀ n x, x ∈ X n → moves g x ∈ X n
  graph R := ∃ E, ∀ g, Holds E g → ∀ x y, R x y → R (moves g x) (moves g y)
  table _ := True
  real _ := True

/- Internal maps are tested on the actual sets, not just on their
cardinals. In the colored interpretation the word blocks give the
surjections and finite support obstructs injections. For the uncolored
interpretation take a singleton type and a label type with equality
as the only word comparison. Non-wellorderability in that interpretation
is the non-choice theorem of the PP paper. -/
theorem main :
    RetainTypes ∧ Recover ∧ ExactFibers ∧ Covariant ∧
    (∀ D : Rows, ∃ N f, Search (Table D N) f ∧ Function.Injective f) ∧
    (Closed ordered ∧ HasCharts ordered ∧ Colors ordered (Function.Embedding.refl _) ∧
      Mat₁ ordered ∧ ¬ Mat₂ ordered ∧ ¬ Choice ordered) ∧
    ∀ (A : Type) (M : World A), Closed M →
      (Mat₂ M → Mat₁ M) ∧
      (HasCharts M → ¬ Mat₂ M) ∧
      (HasRigidCharts M → ¬ Mat₁ M ∧ ¬ Mat₂ M) ∧
      (∀ b, Colors M b → Mat₁ M ∧ ¬ Choice M) ∧
      (HasCharts M → (∃ b, Colors M b) → Mat₁ M ∧ ¬ Mat₂ M ∧ ¬ Choice M) := by
  sorry

end OMA.S_mo_397131
