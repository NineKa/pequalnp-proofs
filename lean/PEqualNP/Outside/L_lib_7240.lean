import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7240

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def onT (x : Fin 6 → Bool) : Prop := Nat.testBit ((734674240 : Nat) + (2794850267 : Nat) * 4294967296) (code x) = true

instance (x : Fin 6 → Bool) : Decidable (onT x) := by unfold onT; infer_instance

def inCube (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)

instance (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Decidable (inCube cube x) := by
  unfold inCube; infer_instance

def ofCode (c : ℕ) : Fin 6 → Bool := fun i => c.testBit i.val

def ptCodes : List ℕ := [11, 12, 19, 22, 24, 29, 32, 35, 38, 42, 49, 50, 52, 63]

def witCodes : List (List ℕ) := [[0, 9, 3, 2, 9, 9, 0, 3, 2, 43, 1, 2, 0, 15], [9, 0, 0, 4, 28, 28, 0, 0, 4, 14, 0, 0, 4, 14], [3, 0, 0, 18, 16, 21, 0, 3, 2, 2, 51, 18, 16, 31], [2, 4, 18, 0, 16, 20, 0, 2, 54, 2, 16, 18, 20, 30], [9, 28, 16, 16, 0, 28, 0, 0, 0, 26, 16, 16, 16, 26], [9, 28, 21, 20, 28, 0, 0, 1, 4, 9, 21, 16, 20, 31], [0, 0, 0, 0, 0, 0, 0, 34, 34, 34, 48, 34, 48, 34], [3, 0, 3, 2, 0, 1, 34, 0, 34, 34, 51, 34, 34, 43], [2, 4, 2, 54, 0, 4, 34, 34, 0, 34, 34, 34, 54, 46], [43, 14, 2, 2, 26, 9, 34, 34, 34, 0, 34, 34, 34, 43], [1, 0, 51, 16, 16, 21, 48, 51, 34, 34, 0, 48, 48, 51], [2, 0, 18, 18, 16, 16, 34, 34, 34, 34, 48, 0, 48, 51], [0, 4, 16, 20, 16, 20, 48, 34, 54, 34, 48, 48, 0, 53], [15, 14, 31, 30, 26, 31, 34, 43, 46, 43, 51, 51, 53, 0]]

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

end PEqualNP.Outside.L_lib_7240

theorem PEqualNP.Outside.L_lib_7240 :
  (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((734674240 : Nat) + (2794850267 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  exact PEqualNP.Outside.L_lib_7240.lower cover hcard hcov
