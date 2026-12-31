module

public import YMFlow.M2.Proofs.Curls.Expand2
public import YMFlow.M2.Proofs.Curls.FormCh
public import YMFlow.Paper.Defs.S6
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# l.curls: the map `F ↦ 𝓕`

`𝓕(p_1,…,p_l)[Xs]` is the value of the construction `mainG` on the chain `toCh F Xs` at the cubes of
the plaquettes. It is multilinear in `Xs` (the chain is, and the construction is linear), hence
continuous (finite dimension), and linear in `F`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

variable {N : ℕ}

/-- A multilinear form on a finite-dimensional space is continuous (expansion in a basis). -/
theorem continuous_multilinear {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : MultilinearMap ℝ (fun _ : Fin n => E) ℝ) : Continuous f := by
  classical
  set b := Module.finBasis ℝ E
  have hf : ⇑f = fun m => ∑ r : Fin n → Fin (Module.finrank ℝ E),
      (∏ i, b.coord (r i) (m i)) * f (fun i => b (r i)) := by
    funext m
    conv_lhs => rw [show m = fun i => ∑ j, b.repr (m i) j • b j from
      funext fun i => (b.sum_repr (m i)).symm]
    rw [f.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [f.map_smul_univ, smul_eq_mul]
    rfl
  rw [hf]
  refine continuous_finsetSum _ fun r _ => ?_
  refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) continuous_const
  exact (LinearMap.continuous_of_finiteDimensional (b.coord (r i))).comp (continuous_apply i)

/-- The value of the construction at plaquettes. -/
def phiVal {k : ℕ} (F : Form N (k + 2)) (ps : Fin (k + 2) → Plaq ℤ) (Xs : Fin (k + 2) → Lie N) : ℝ :=
  (mainG k).T (toCh F Xs) (fun s => pc (ps s))

/-- The construction at plaquettes, as a multilinear map. -/
def phiML {k : ℕ} (F : Form N (k + 2)) (ps : Fin (k + 2) → Plaq ℤ) :
    MultilinearMap ℝ (fun _ : Fin (k + 2) => Lie N) ℝ :=
  MultilinearMap.mk' (phiVal F ps)
    (fun Xs s X Y => by simp only [phiVal, toCh_update_add, map_add, Pi.add_apply])
    (fun Xs s c X => by simp only [phiVal, toCh_update_smul, map_smul, Pi.smul_apply, smul_eq_mul])

/-- The construction at plaquettes, as a continuous multilinear map. -/
def phiC {k : ℕ} (F : Form N (k + 2)) (ps : Fin (k + 2) → Plaq ℤ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (k + 2) => Lie N) ℝ :=
  { phiML F ps with cont := continuous_multilinear (phiML F ps) }

theorem phiC_apply {k : ℕ} (F : Form N (k + 2)) (ps : Fin (k + 2) → Plaq ℤ) (Xs : Fin (k + 2) → Lie N) :
    phiC F ps Xs = (mainG k).T (toCh F Xs) (fun s => pc (ps s)) := rfl

/-- **The map `F ↦ 𝓕`**, linear on all forms. -/
def phi (N k : ℕ) : Form N (k + 2) →ₗ[ℝ] PForm N (k + 2) where
  toFun F := fun ps => phiC F ps
  map_add' F G := by
    funext ps
    ext Xs
    simp only [Pi.add_apply, add_apply, phiC_apply, toCh_add, map_add]
  map_smul' c F := by
    funext ps
    ext Xs
    simp only [Pi.smul_apply, smul_apply, phiC_apply, toCh_smul, map_smul,
      RingHom.id_apply, smul_eq_mul]

theorem phi_apply {k : ℕ} (F : Form N (k + 2)) (ps : Fin (k + 2) → Plaq ℤ) (Xs : Fin (k + 2) → Lie N) :
    phi N k F ps Xs = (mainG k).T (toCh F Xs) (fun s => pc (ps s)) := rfl

/-- `𝓕` is translation invariant. -/
theorem phi_transInv {k : ℕ} {F : Form N (k + 2)} (hF : F.TransInv) {ν : ℝ} (hν : 0 < ν)
    (hfin : F.wnorm ν ≠ ⊤) : (phi N k F).TransInv := by
  intro x ps
  ext Xs
  rw [phi_apply, phi_apply]
  exact ((mainG k).good _ (good_toCh hF hν hfin Xs)).1 x (fun s => pc (ps s))

theorem toCh_conj {n : ℕ} {F : Form N n} (hF : F.ConjInv) (V : SU N) (Xs : Fin n → Lie N) :
    toCh F (fun s => adSU V (Xs s)) = toCh F Xs := by
  funext cs
  simp only [toCh]
  split_ifs
  · exact hF V _ Xs
  · rfl

/-- `𝓕` inherits the invariance under conjugation by constants. -/
theorem phi_conjInv {k : ℕ} {F : Form N (k + 2)} (hF : F.ConjInv) : (phi N k F).ConjInv := by
  intro V ps Xs
  rw [phi_apply, phi_apply, toCh_conj hF]

end YMFlow.M2.Proofs.Curls
