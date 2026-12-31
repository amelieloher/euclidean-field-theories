module

public import SigmaModel.Proofs.Drift.FoldedJets.CommonActionJets
public import SigmaModel.Proofs.Drift.FiniteConditional.Calculus
import all SigmaModel.Proofs.Drift.FiniteJoint.JointPhase

/-!
# The common chart has the two action coefficients of L2260–2263,
with the coarse energy separated.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open DriftFinite DriftFiniteJoint DriftFiniteConditionalAux
open scoped Matrix

noncomputable section

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y]
    [DecidableEq Y] (I : SigmaModel.FormalInput (Site s s) Y) (v : Y → Amb d)
    {κ : Lattice → ℝ} {F : FormClass} (hκ : IsForm F κ) (D : ExactInputData I κ)
    (hP : I.fine = Periods.square s s) (hSym : I.sym = Finset.univ)

def commonTime (κ : Lattice → ℝ) (w : Site s s → Amb (d+1)) (t : ℝ) : ℝ :=
  let u := fun x => readTail (w x)
  coarseTime I v t - scaledEnergy I.fine κ I.poly u 1 t -
    scaledObservation (Matrix.of I.ops.avg) u v t + scaledArea u t +
    (affineNorm (Matrix.of I.full) (commonOffset (X := Site s s) v) w -
      affineNorm (Matrix.of I.full) (commonOffset (X := Site s s) v) (commonMean I v))/2

omit [Fintype Y] [DecidableEq Y] in
private theorem energy_scale_smooth (κ : Lattice → ℝ) (u : Site s s → Amb d) {r : ℕ∞} :
    ContDiff ℝ r (scaledEnergy I.fine κ I.poly u 1) := by
  let E (z : ((Site s s → Amb d) × ℝ) × ℝ) := scaledEnergy I.fine κ I.poly z.1.1 z.1.2 z.2
  let e (t : ℝ) : ((Site s s → Amb d) × ℝ) × ℝ := ((u,1),t)
  have hE : ContDiff ℝ r E := scaledEnergy_smooth I.fine κ I.poly (d := d) (k := r)
  have he : ContDiff ℝ r e := contDiff_const.prodMk contDiff_id
  change ContDiff ℝ r (E ∘ e)
  exact hE.comp he

private theorem area_scale_smooth (u : Site s s → Amb d) {r : ℕ∞} :
    ContDiff ℝ r (scaledArea u) := by
  let A (z : (Site s s → Amb d) × ℝ) := scaledArea z.1 z.2
  let a (t : ℝ) : (Site s s → Amb d) × ℝ := (u,t)
  have hA : ContDiff ℝ r A := scaledArea_smooth (X := Site s s) (d := d) (k := r)
  have ha : ContDiff ℝ r a := contDiff_const.prodMk contDiff_id
  change ContDiff ℝ r (A ∘ a)
  exact hA.comp ha

omit [DecidableEq Y] in
theorem common_time_smooth (κ : Lattice → ℝ) (w : Site s s → Amb (d+1)) {r : ℕ∞} :
    ContDiff ℝ r (commonTime I v κ w) := by
  let u := fun x => readTail (w x)
  have he := energy_scale_smooth I κ u (r := r)
  have ho : ContDiff ℝ r (scaledObservation (Matrix.of I.ops.avg) u v) :=
    (scaledObservation_path_smooth (Matrix.of I.ops.avg) u v).of_le (by exact_mod_cast le_top)
  have ha := area_scale_smooth u (r := r)
  have hc := coarse_time_smooth I v (r := r)
  unfold commonTime
  dsimp only
  exact (((hc.sub he).sub ho).add ha).add contDiff_const

include hκ D hP in
theorem common_time_zero (w : Site s s → Amb (d+1))
    (htan : ∀ x, inner ℝ (pole d) (w x) = 0) : commonTime I v κ w 0 = 0 := by
  let u := fun x => readTail (w x)
  let Q := Matrix.of I.ops.avg
  have hQ (y : Y) : ∑ x, Q y x = 1 := by
    simpa only [Q, Matrix.of_apply,tsum_fintype] using (D.mass.avg y).tsum_eq
  have hE : scaledEnergy I.fine κ I.poly u 1 0 =
      driftFiniteQuadratic (foldKernel I.fine.lift I.fine.proj (convKer κ)) u := by
    rw [hP, ← radialEnergy_eq_scaled, mul_zero, radialEnergy_origin hκ]
    rfl
  have hO := scaledObservation_origin Q hQ u v
  have hA := (scaledArea_coeff u).1
  have hcost := common_affine_cost I v D w htan
  have hm := common_affine_mean I v D
  unfold commonTime
  dsimp only
  rw [hE,hO,hA,sub_div,hcost,hm]
  unfold Q u
  simp only [Matrix.of_apply]
  ring

theorem square_composition_coeff (f : ℝ → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (k : Fin 3) :
    driftFiniteCoeff (2*k.val) (fun g => f (g^2)) = driftFiniteCoeff k.val f := by
  have hs : ContDiffAt ℝ (2*k.val+2 : ℕ) (fun g => f (g^2)) 0 :=
    ((hf.comp (contDiff_id.pow 2)).contDiffAt).of_le (by
      change ((↑(2*k.val+2) : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  have h := square_mul_coeff (fun g => f (g^2)) (2*k.val) hs
  have h' := radial_jet f hf k
  rw [← h']
  unfold driftFiniteCoeff
  rw [div_eq_inv_mul,div_eq_inv_mul]
  exact h.symm

omit [DecidableEq Y] in
include hκ hP in
theorem common_time_coeff (w : Site s s → Amb (d+1)) (hs : 3 ≤ s)
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound I.poly σ K)
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet Finset.univ κ I.poly T)
    (hQ : ∀ y, ∑ x, I.ops.avg y x = 1) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    let u := fun x => readTail (w x)
    driftFiniteCoeff k (commonTime I v κ w) =
      driftFiniteCoeff k (coarseTime I v) -
      driftFiniteCoeff k (fun t =>
        driftFiniteJointAction (Matrix.of I.ops.avg) ((T.eval t).fold I.fine) t u v) -
      driftFiniteCoeff k (scaledArea v) := by
  intro u
  let Q := Matrix.of I.ops.avg
  let G (t : ℝ) := -scaledEnergy I.fine κ I.poly u 1 t -
    scaledObservation Q u v t + scaledArea u t + scaledArea v t
  have hG : ContDiff ℝ 2 G :=
    (((energy_path_smooth I.fine κ I.poly u).neg.sub
      ((scaledObservation_path_smooth Q u v).of_le (by simp))).add
      (area_path_smooth u)).add (area_path_smooth v)
  have hC : ContDiffAt ℝ 2 (coarseTime I v) 0 := (coarse_time_smooth I v).contDiffAt
  have hv : ContDiffAt ℝ 2 (scaledArea v) 0 := (area_path_smooth v).contDiffAt
  have hphys := physical_phase_coefficients hκ hs ha hh hT hjet Q hQ u v
  rw [← hP] at hphys
  have he : commonTime I v κ w = fun t => coarseTime I v t + G t - scaledArea v t +
      (affineNorm (Matrix.of I.full) (commonOffset (X := Site s s) v) w -
        affineNorm (Matrix.of I.full) (commonOffset (X := Site s s) v) (commonMean I v))/2 := by
    funext t
    unfold commonTime G
    ring
  rw [he]
  rcases hk with rfl | rfl
  all_goals
    rw [coeff_add (((hC.of_le (by norm_num)).add
      (hG.contDiffAt.of_le (by norm_num))).sub (hv.of_le (by norm_num))) contDiffAt_const,
      coeff_const _ (by decide), add_zero,
      coeff_sub ((hC.of_le (by norm_num)).add (hG.contDiffAt.of_le (by norm_num)))
        (hv.of_le (by norm_num)),
      coeff_add (hC.of_le (by norm_num)) (hG.contDiffAt.of_le (by norm_num))]
  · rw [show driftFiniteCoeff 1 G = _ from hphys.1]
    ring
  · rw [show driftFiniteCoeff 2 G = _ from hphys.2]
    ring

end

end SigmaModel.DriftFoldedJets

