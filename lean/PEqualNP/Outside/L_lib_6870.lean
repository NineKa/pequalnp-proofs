import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6870

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def onT (x : Fin 6 → Bool) : Prop := Nat.testBit ((3500600515 : Nat) + (2874908352 : Nat) * 4294967296) (code x) = true

instance (x : Fin 6 → Bool) : Decidable (onT x) := by unfold onT; infer_instance

def inCube (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)

instance (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Decidable (inCube cube x) := by
  unfold inCube; infer_instance

def ofCode (c : ℕ) : Fin 6 → Bool := fun i => c.testBit i.val

def ptCodes : List ℕ := [0, 13, 14, 17, 18, 23, 28, 38, 41, 42, 44, 47, 51, 52, 56, 61]

def witCodes : List (List ℕ) := [[0, 4, 2, 16, 2, 2, 4, 2, 8, 2, 4, 2, 2, 4, 8, 4], [4, 0, 12, 5, 2, 5, 12, 4, 9, 8, 12, 45, 3, 4, 8, 29], [2, 12, 0, 2, 2, 22, 12, 46, 8, 46, 12, 46, 2, 4, 8, 12], [16, 5, 2, 0, 16, 19, 16, 2, 9, 2, 4, 3, 19, 16, 16, 25], [2, 2, 2, 16, 0, 19, 16, 2, 2, 2, 2, 2, 19, 16, 16, 16], [2, 5, 22, 19, 19, 0, 20, 22, 3, 2, 4, 55, 19, 20, 16, 29], [4, 12, 12, 16, 16, 20, 0, 4, 8, 8, 12, 12, 16, 20, 24, 29], [2, 4, 46, 2, 2, 22, 4, 0, 32, 34, 36, 46, 34, 36, 32, 36], [8, 9, 8, 9, 2, 3, 8, 32, 0, 40, 40, 45, 33, 32, 40, 45], [2, 8, 46, 2, 2, 2, 8, 34, 40, 0, 40, 46, 34, 32, 40, 40], [4, 12, 12, 4, 2, 4, 12, 36, 40, 40, 0, 45, 32, 36, 40, 45], [2, 45, 46, 3, 2, 55, 12, 46, 45, 46, 45, 0, 35, 36, 40, 45], [2, 3, 2, 19, 19, 19, 16, 34, 33, 34, 32, 35, 0, 50, 50, 53], [4, 4, 4, 16, 16, 20, 20, 36, 32, 32, 36, 36, 50, 0, 60, 53], [8, 8, 8, 16, 16, 16, 24, 32, 40, 40, 40, 40, 50, 60, 0, 60], [4, 29, 12, 25, 16, 29, 29, 36, 45, 40, 45, 45, 53, 53, 60, 0]]

def pt (k : Fin 16) : Fin 6 → Bool := ofCode (ptCodes.getD k.val 0)

def wit (k k' : Fin 16) : Fin 6 → Bool := ofCode ((witCodes.getD k.val []).getD k'.val 0)

set_option maxRecDepth 1000000 in
theorem ptOn : ∀ k : Fin 16, onT (pt k) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem witOff : ∀ k k' : Fin 16, k ≠ k' → ¬ onT (wit k k') := by decide +kernel

set_option maxRecDepth 1000000 in
theorem witIn : ∀ (cube : Fin 6 → Fin 3) (k k' : Fin 16), k ≠ k' →
    inCube cube (pt k) → inCube cube (pt k') → inCube cube (wit k k') := by decide +kernel

theorem lower (cover : Finset (Fin 6 → Fin 3)) (hcard : cover.card ≤ 15)
    (hcov : ∀ x : Fin 6 → Bool, onT x ↔ ∃ cube ∈ cover, inCube cube x) : False := by
  have hex : ∀ k : Fin 16, ∃ cube ∈ cover, inCube cube (pt k) := fun k => (hcov (pt k)).mp (ptOn k)
  choose f hf using hex
  have hinj : ∀ k k' : Fin 16, f k = f k' → k = k' := by
    intro k k' h
    by_contra hne
    have h1 : inCube (f k) (pt k') := by rw [h]; exact (hf k').2
    have h2 := witIn (f k) k k' hne (hf k).2 h1
    exact witOff k k' hne ((hcov (wit k k')).mpr ⟨f k, (hf k).1, h2⟩)
  have hle : (Finset.univ : Finset (Fin 16)).card ≤ cover.card :=
    Finset.card_le_card_of_injOn f (fun k _ => (hf k).1) (fun a _ b _ h => hinj a b h)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

end PEqualNP.Outside.L_lib_6870

theorem PEqualNP.Outside.L_lib_6870 :
  (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3500600515 : Nat) + (2874908352 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  exact PEqualNP.Outside.L_lib_6870.lower cover hcard hcov
