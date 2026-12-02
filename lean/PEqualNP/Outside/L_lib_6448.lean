import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6448

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def onT (x : Fin 6 → Bool) : Prop := Nat.testBit ((2318510049 : Nat) + (1806656553 : Nat) * 4294967296) (code x) = true

instance (x : Fin 6 → Bool) : Decidable (onT x) := by unfold onT; infer_instance

def inCube (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)

instance (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Decidable (inCube cube x) := by
  unfold inCube; infer_instance

def ofCode (c : ℕ) : Fin 6 → Bool := fun i => c.testBit i.val

def ptCodes : List ℕ := [5, 6, 9, 10, 20, 31, 32, 35, 50, 55, 56, 59, 61, 62]

def witCodes : List (List ℕ) := [[0, 4, 1, 1, 4, 23, 1, 1, 1, 23, 1, 1, 29, 4], [4, 0, 1, 2, 4, 14, 2, 2, 2, 22, 2, 2, 4, 14], [1, 1, 0, 11, 1, 11, 1, 1, 1, 1, 24, 11, 29, 11], [1, 2, 11, 0, 2, 11, 2, 2, 2, 2, 24, 11, 11, 14], [4, 4, 1, 2, 0, 22, 4, 1, 18, 22, 24, 17, 28, 22], [23, 14, 11, 11, 22, 0, 1, 3, 18, 23, 24, 63, 29, 30], [1, 2, 1, 2, 4, 1, 0, 33, 34, 33, 40, 33, 33, 34], [1, 2, 1, 2, 1, 3, 33, 0, 34, 39, 33, 43, 33, 34], [1, 2, 1, 2, 18, 18, 34, 34, 0, 54, 58, 58, 52, 54], [23, 22, 1, 2, 22, 23, 33, 39, 54, 0, 52, 63, 63, 54], [1, 2, 24, 24, 24, 24, 40, 33, 58, 52, 0, 58, 60, 58], [1, 2, 11, 11, 17, 63, 33, 43, 58, 63, 58, 0, 63, 58], [29, 4, 29, 11, 28, 29, 33, 33, 52, 63, 60, 63, 0, 60], [4, 14, 11, 14, 22, 30, 34, 34, 54, 54, 58, 58, 60, 0]]

def pt (k : Fin 14) : Fin 6 → Bool := ofCode (ptCodes.getD k.val 0)

def wit (k k' : Fin 14) : Fin 6 → Bool := ofCode ((witCodes.getD k.val []).getD k'.val 0)

set_option maxRecDepth 1000000 in
theorem ptOn : ∀ k : Fin 14, onT (pt k) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem witOff : ∀ k k' : Fin 14, k ≠ k' → ¬ onT (wit k k') := by decide +kernel

set_option maxRecDepth 1000000 in
theorem witIn : ∀ (cube : Fin 6 → Fin 3) (k k' : Fin 14), k ≠ k' →
    inCube cube (pt k) → inCube cube (pt k') → inCube cube (wit k k') := by decide +kernel

theorem lower (cover : Finset (Fin 6 → Fin 3)) (hcard : cover.card ≤ 13)
    (hcov : ∀ x : Fin 6 → Bool, onT x ↔ ∃ cube ∈ cover, inCube cube x) : False := by
  have hex : ∀ k : Fin 14, ∃ cube ∈ cover, inCube cube (pt k) := fun k => (hcov (pt k)).mp (ptOn k)
  choose f hf using hex
  have hinj : ∀ k k' : Fin 14, f k = f k' → k = k' := by
    intro k k' h
    by_contra hne
    have h1 : inCube (f k) (pt k') := by rw [h]; exact (hf k').2
    have h2 := witIn (f k) k k' hne (hf k).2 h1
    exact witOff k k' hne ((hcov (wit k k')).mpr ⟨f k, (hf k).1, h2⟩)
  have hle : (Finset.univ : Finset (Fin 14)).card ≤ cover.card :=
    Finset.card_le_card_of_injOn f (fun k _ => (hf k).1) (fun a _ b _ h => hinj a b h)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

end PEqualNP.Outside.L_lib_6448

theorem PEqualNP.Outside.L_lib_6448 :
  (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2318510049 : Nat) + (1806656553 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  exact PEqualNP.Outside.L_lib_6448.lower cover hcard hcov
