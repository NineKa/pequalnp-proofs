import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7334

def P5 (x : Fin 5 → ZMod 2) : ZMod 2 := x 0 + x 1 + x 2 + x 3 * x 4
def mom2 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 2 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => x j) else (0 : ZMod 2)
def mom3 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 3 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => if x j = (1 : ZMod 2) then (1 : ZMod 3) else (0 : ZMod 3)) else (0 : ZMod 3)

def S3 : Fin 16 → Finset (Fin 5) := ![(∅ : Finset (Fin 5)), ({0} : Finset (Fin 5)), ({1} : Finset (Fin 5)), ({2} : Finset (Fin 5)), ({3} : Finset (Fin 5)), ({4} : Finset (Fin 5)), ({0,1} : Finset (Fin 5)), ({0,2} : Finset (Fin 5)), ({0,3} : Finset (Fin 5)), ({0,4} : Finset (Fin 5)), ({1,2} : Finset (Fin 5)), ({1,3} : Finset (Fin 5)), ({1,4} : Finset (Fin 5)), ({2,3} : Finset (Fin 5)), ({2,4} : Finset (Fin 5)), ({3,4} : Finset (Fin 5))]

def S2 : Fin 13 → Finset (Fin 5) := ![(∅ : Finset (Fin 5)), ({0} : Finset (Fin 5)), ({1} : Finset (Fin 5)), ({2} : Finset (Fin 5)), ({3} : Finset (Fin 5)), ({4} : Finset (Fin 5)), ({0,1} : Finset (Fin 5)), ({0,2} : Finset (Fin 5)), ({0,3} : Finset (Fin 5)), ({0,4} : Finset (Fin 5)), ({1,2} : Finset (Fin 5)), ({1,3} : Finset (Fin 5)), ({1,4} : Finset (Fin 5))]

def p3 (y : ZMod 2) : Fin 16 → Fin 5 → ZMod 2 :=
  if y = 0 then ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1], ![0, 1, 1, 0, 0], ![0, 1, 1, 0, 1], ![0, 1, 1, 1, 0], ![1, 0, 0, 1, 1], ![1, 0, 1, 0, 0], ![1, 0, 1, 0, 1], ![1, 0, 1, 1, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 1], ![1, 1, 0, 1, 0], ![1, 1, 1, 1, 1]]
  else ![![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0], ![0, 0, 1, 0, 1], ![0, 0, 1, 1, 0], ![0, 1, 0, 0, 0], ![0, 1, 0, 0, 1], ![0, 1, 0, 1, 0], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1], ![1, 0, 0, 1, 0], ![1, 0, 1, 1, 1], ![1, 1, 0, 1, 1], ![1, 1, 1, 0, 0], ![1, 1, 1, 0, 1], ![1, 1, 1, 1, 0]]

def B3 (y : ZMod 2) : Fin 16 → Fin 16 → ZMod 3 :=
  if y = 0 then ![![1, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2, 1], ![0, 2, 2, 2, 0, 1, 2, 2, 0, 1, 2, 0, 1, 0, 1, 2], ![0, 2, 2, 2, 1, 0, 2, 2, 1, 0, 2, 1, 0, 1, 0, 2], ![0, 2, 2, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1], ![0, 2, 0, 2, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], ![0, 0, 2, 2, 0, 0, 1, 1, 0, 1, 2, 0, 2, 0, 2, 2], ![0, 0, 2, 2, 0, 0, 1, 1, 1, 0, 2, 2, 0, 2, 0, 2], ![0, 0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1], ![0, 2, 0, 2, 0, 0, 1, 2, 0, 2, 1, 0, 1, 0, 2, 2], ![0, 2, 0, 2, 0, 0, 1, 2, 2, 0, 1, 1, 0, 2, 0, 2], ![0, 0, 0, 1, 0, 0, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1], ![0, 2, 2, 0, 0, 0, 2, 1, 0, 2, 1, 0, 2, 0, 1, 2], ![0, 2, 2, 0, 0, 0, 2, 1, 2, 0, 1, 2, 0, 1, 0, 2], ![0, 2, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 1]]
  else ![![0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1], ![2, 1, 1, 1, 0, 2, 2, 1, 0, 1, 1, 0, 1, 0, 2, 2], ![2, 1, 1, 1, 2, 0, 2, 1, 1, 0, 1, 1, 0, 2, 0, 2], ![0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 2, 1], ![2, 1, 1, 1, 0, 2, 1, 2, 0, 1, 1, 0, 2, 0, 1, 2], ![2, 1, 1, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2], ![2, 1, 1, 1, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1], ![2, 1, 1, 1, 0, 2, 1, 1, 0, 2, 2, 0, 1, 0, 1, 2], ![2, 1, 1, 1, 2, 0, 1, 1, 2, 0, 2, 1, 0, 1, 0, 2], ![2, 1, 1, 1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1], ![2, 1, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1], ![1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 1, 2, 2, 0, 2, 2, 0, 2, 0, 2, 2], ![0, 0, 0, 0, 1, 0, 2, 2, 2, 0, 2, 2, 0, 2, 0, 2]]

def p2 (y : ZMod 2) : Fin 13 → Fin 5 → ZMod 2 :=
  if y = 0 then ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1], ![0, 1, 1, 0, 0], ![0, 1, 1, 0, 1], ![0, 1, 1, 1, 0], ![1, 0, 0, 1, 1], ![1, 0, 1, 0, 0], ![1, 0, 1, 0, 1], ![1, 0, 1, 1, 0], ![1, 1, 0, 0, 0]]
  else ![![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0], ![0, 0, 1, 0, 1], ![0, 0, 1, 1, 0], ![0, 1, 0, 0, 0], ![0, 1, 0, 0, 1], ![0, 1, 0, 1, 0], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1], ![1, 0, 0, 1, 0], ![1, 0, 1, 1, 1], ![1, 1, 0, 1, 1]]

def B2 (y : ZMod 2) : Fin 13 → Fin 13 → ZMod 2 :=
  if y = 0 then ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1], ![0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1], ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]
  else ![![1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1], ![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]

def C2 (y : ZMod 2) (S : Finset (Fin 5)) : Fin 13 → ZMod 2 :=
  if y = 0 then
    if S = ({3,4} : Finset (Fin 5)) then ![0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    else if S = ({2,3} : Finset (Fin 5)) then ![0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0]
    else if S = ({2,4} : Finset (Fin 5)) then ![0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]
    else fun i => if S2 i = S then 1 else 0
  else
    if S = ({3,4} : Finset (Fin 5)) then ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    else if S = ({2,3} : Finset (Fin 5)) then ![1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0]
    else if S = ({2,4} : Finset (Fin 5)) then ![1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1]
    else fun i => if S2 i = S then 1 else 0

theorem rankLemma {K X : Type} [Field K] (k : ℕ) (b : Fin k → (X → K)) (gen : Set (X → K))
    (hsub : ∀ i, b i ∈ gen)
    (hspan : ∀ v ∈ gen, ∃ c : Fin k → K, v = fun x => Finset.univ.sum (fun i => c i * b i x))
    (p : Fin k → X) (B : Fin k → Fin k → K)
    (hinv : ∀ i j, Finset.univ.sum (fun l => b i (p l) * B l j) = if i = j then 1 else 0) :
    Module.finrank K (Submodule.span K gen) = k := by
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ∀ l, Finset.univ.sum (fun j => g j * b j (p l)) = 0 := fun l => by
      have h := congrFun hg (p l)
      simpa [Finset.sum_apply] using h
    calc g i = Finset.univ.sum (fun j => g j * (if j = i then 1 else 0)) := by simp
      _ = Finset.univ.sum (fun j => g j * Finset.univ.sum (fun l => b j (p l) * B l i)) := by
          simp only [hinv]
      _ = Finset.univ.sum (fun l => Finset.univ.sum (fun j => g j * b j (p l)) * B l i) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [mul_assoc]
      _ = 0 := by simp [h1]
  have hs : Submodule.span K gen = Submodule.span K (Set.range b) := by
    apply le_antisymm
    · apply Submodule.span_le.2
      intro v hv
      obtain ⟨c, rfl⟩ := hspan v hv
      have e : (fun x => Finset.univ.sum (fun i => c i * b i x)) = Finset.univ.sum (fun i => c i • b i) := by
        ext x
        simp [Finset.sum_apply]
      rw [e]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact hsub i
  rw [hs, finrank_span_eq_card hli]
  simp

theorem card3 : ∀ i, (S3 i).card ≤ 2 := by decide
theorem card2 : ∀ i, (S2 i).card ≤ 2 := by decide

theorem span3 : ∀ y : ZMod 2, ∀ S : Finset (Fin 5), S.card ≤ 2 → ∀ x : Fin 5 → ZMod 2,
    mom3 y S x = Finset.univ.sum (fun i => (if S3 i = S then (1 : ZMod 3) else 0) * mom3 y (S3 i) x) := by
  decide +kernel

theorem span2 : ∀ y : ZMod 2, ∀ S : Finset (Fin 5), S.card ≤ 2 → ∀ x : Fin 5 → ZMod 2,
    mom2 y S x = Finset.univ.sum (fun i => C2 y S i * mom2 y (S2 i) x) := by
  decide +kernel

theorem inv3 : ∀ y : ZMod 2, ∀ i j : Fin 16,
    Finset.univ.sum (fun l => mom3 y (S3 i) (p3 y l) * B3 y l j) = if i = j then 1 else 0 := by
  decide +kernel

theorem inv2 : ∀ y : ZMod 2, ∀ i j : Fin 13,
    Finset.univ.sum (fun l => mom2 y (S2 i) (p2 y l) * B2 y l j) = if i = j then 1 else 0 := by
  decide +kernel

theorem rank3 (y : ZMod 2) : Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
    {v : (Fin 5 → ZMod 2) → ZMod 3 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom3 y S}) = 16 :=
  rankLemma 16 (fun i => mom3 y (S3 i)) _ (fun i => ⟨S3 i, card3 i, rfl⟩)
    (fun v hv => by
      obtain ⟨S, hS, rfl⟩ := hv
      exact ⟨fun i => if S3 i = S then 1 else 0, funext (span3 y S hS)⟩)
    (p3 y) (B3 y) (inv3 y)

theorem rank2 (y : ZMod 2) : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
    {v : (Fin 5 → ZMod 2) → ZMod 2 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom2 y S}) = 13 :=
  rankLemma 13 (fun i => mom2 y (S2 i)) _ (fun i => ⟨S2 i, card2 i, rfl⟩)
    (fun v hv => by
      obtain ⟨S, hS, rfl⟩ := hv
      exact ⟨C2 y S, funext (span2 y S hS)⟩)
    (p2 y) (B2 y) (inv2 y)

def M0 : Fin 3 → Fin 3 → ℤ := ![![0, 1, 0], ![0, 0, 0], ![1, -1, 0]]

theorem part1 : (∀ a : Fin 3, M0 a a = 0) ∧
  (∀ a : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun b : Fin 3 => M0 a b) = (if a = 0 then (1 : ℤ) else (0 : ℤ))) ∧
  (∀ b : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun a : Fin 3 => M0 a b) = (if b = 0 then (1 : ℤ) else (0 : ℤ))) := by
  decide +kernel

def w0 (y : ZMod 2) (x : Fin 5 → ZMod 2) : ℤ :=
  if y = 0 then (if x = ![0, 0, 0, 0, 0] then 1 else 0)
  else if x = ![0, 0, 1, 0, 1] then 1 else if x = ![0, 1, 0, 1, 0] then 1
  else if x = ![0, 1, 1, 1, 1] then -1 else 0

theorem part2 : ∀ y : ZMod 2,
  (∀ x : Fin 5 → ZMod 2, P5 x ≠ y → w0 y x = 0) ∧
  (Finset.univ : Finset (Fin 5 → ZMod 2)).sum (w0 y) = 1 ∧
  (∀ j : Fin 5, (Finset.univ : Finset (Fin 5 → ZMod 2)).sum (fun x : Fin 5 → ZMod 2 =>
    w0 y x * (if x j = (1 : ZMod 2) then (1 : ℤ) else (0 : ℤ))) = 0) := by
  decide +kernel

end PEqualNP.Outside.L_lib_7334

theorem PEqualNP.Outside.L_lib_7334 :
  (let P5 (x : Fin 5 → ZMod 2) : ZMod 2 := x 0 + x 1 + x 2 + x 3 * x 4
let mom2 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 2 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => x j) else (0 : ZMod 2)
let mom3 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 3 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => if x j = (1 : ZMod 2) then (1 : ZMod 3) else (0 : ZMod 3)) else (0 : ZMod 3)
let span2 (y : ZMod 2) : Submodule (ZMod 2) ((Fin 5 → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) {v : (Fin 5 → ZMod 2) → ZMod 2 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom2 y S}
let span3 (y : ZMod 2) : Submodule (ZMod 3) ((Fin 5 → ZMod 2) → ZMod 3) :=
  Submodule.span (ZMod 3) {v : (Fin 5 → ZMod 2) → ZMod 3 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom3 y S}
(∃ M : Fin 3 → Fin 3 → ℤ,
  (∀ a : Fin 3, M a a = 0) ∧
  (∀ a : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun b : Fin 3 => M a b) = (if a = 0 then (1 : ℤ) else (0 : ℤ))) ∧
  (∀ b : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun a : Fin 3 => M a b) = (if b = 0 then (1 : ℤ) else (0 : ℤ)))) ∧
(∀ y : ZMod 2, ∃ w : (Fin 5 → ZMod 2) → ℤ,
  (∀ x : Fin 5 → ZMod 2, P5 x ≠ y → w x = 0) ∧
  (Finset.univ : Finset (Fin 5 → ZMod 2)).sum w = 1 ∧
  (∀ j : Fin 5, (Finset.univ : Finset (Fin 5 → ZMod 2)).sum (fun x : Fin 5 → ZMod 2 =>
    w x * (if x j = (1 : ZMod 2) then (1 : ℤ) else (0 : ℤ))) = 0)) ∧
(∀ y : ZMod 2, Module.finrank (ZMod 2) (span2 y) = 13 ∧ Module.finrank (ZMod 3) (span3 y) = 16)) :=
  ⟨⟨PEqualNP.Outside.L_lib_7334.M0, PEqualNP.Outside.L_lib_7334.part1⟩, fun y => ⟨PEqualNP.Outside.L_lib_7334.w0 y, PEqualNP.Outside.L_lib_7334.part2 y⟩,
    fun y => ⟨PEqualNP.Outside.L_lib_7334.rank2 y, PEqualNP.Outside.L_lib_7334.rank3 y⟩⟩
