import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7144

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def onT (x : Fin 6 → Bool) : Prop := Nat.testBit ((1522073915 : Nat) + (2965842737 : Nat) * 4294967296) (code x) = true

instance (x : Fin 6 → Bool) : Decidable (onT x) := by unfold onT; infer_instance

def inCube (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)

instance (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Decidable (inCube cube x) := by
  unfold inCube; infer_instance

def ofCode (c : ℕ) : Fin 6 → Bool := fun i => c.testBit i.val

def ptCodes : List ℕ := [1, 8, 16, 19, 21, 25, 30, 36, 43, 45, 49, 50, 60, 63]

def witCodes : List (List ℕ) := [[0, 9, 17, 17, 17, 9, 2, 33, 9, 9, 17, 2, 9, 7], [9, 0, 24, 2, 9, 9, 10, 12, 9, 9, 9, 2, 12, 9], [17, 24, 0, 17, 17, 17, 18, 52, 2, 9, 17, 18, 24, 17], [17, 2, 17, 0, 17, 17, 18, 2, 11, 7, 17, 18, 17, 31], [17, 9, 17, 17, 0, 17, 22, 52, 7, 13, 17, 17, 29, 29], [9, 9, 17, 17, 17, 0, 24, 9, 9, 9, 17, 17, 24, 29], [2, 10, 18, 18, 22, 24, 0, 6, 10, 12, 17, 18, 62, 31], [33, 12, 52, 2, 52, 9, 6, 0, 33, 44, 33, 34, 44, 38], [9, 9, 2, 11, 7, 9, 10, 33, 0, 47, 33, 34, 42, 47], [9, 9, 9, 7, 13, 9, 12, 44, 47, 0, 33, 33, 44, 47], [17, 9, 17, 17, 17, 17, 17, 33, 33, 33, 0, 51, 52, 51], [2, 2, 18, 18, 17, 17, 18, 34, 34, 33, 51, 0, 52, 51], [9, 12, 24, 17, 29, 24, 62, 44, 42, 44, 52, 52, 0, 62], [7, 9, 17, 31, 29, 29, 31, 38, 47, 47, 51, 51, 62, 0]]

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

end PEqualNP.Outside.L_lib_7144

theorem PEqualNP.Outside.L_lib_7144 :
  (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1522073915 : Nat) + (2965842737 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  exact PEqualNP.Outside.L_lib_7144.lower cover hcard hcov
