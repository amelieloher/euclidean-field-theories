module

public import SigmaModel.Proofs.Lift.BandFine.Plane
public import SigmaModel.Proofs.Lift.BandFine.Geometry
import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Folding the fine prediction rows

For `LiftBandFineMatrices`, L4207–L4211. Fold the lifted edge, including its
forward endpoint, and sum a translation-invariant exponential majorant.
-/

public section

open scoped Matrix

namespace SigmaModel.LiftBandFine

noncomputable section

variable {φ : ℝ → ℝ} {L : ℕ} {X : TorusChain} {n : ℕ}
  {A : ℕ → ℝ} {F : FormClass} {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}

private theorem prediction_shift (hg : (ordinaryGrid φ L).IsRegular A)
    (hκ : ∀ a, IsForm F (κ a)) (ht : IsFreeTower (fun _ : ℕ => ordinaryGrid φ L) κ C)
    (i m : ℕ) (x Y Z : Lattice) :
    predChain (fun _ : ℕ => ordinaryGrid φ L) C i m (x + (L ^ m) • Z) (Y + Z) =
      predChain (fun _ : ℕ => ordinaryGrid φ L) C i m x Y := by
  induction m generalizing x Y Z with
  | zero => simp [predChain, kerOne]
  | succ m ih =>
    let z := L • Z
    have hz : (L ^ (m + 1)) • Z = (L ^ m) • z := by rw [pow_succ, mul_smul]
    simp only [predChain, kerMul, hz]
    rw [← (Equiv.addRight z).tsum_eq
      (fun w => predChain (fun _ : ℕ => ordinaryGrid φ L) C i m (x + (L ^ m) • z) w *
        (ordinaryGrid φ L).pred (C (i + m)) w (Y + Z))]
    apply tsum_congr
    intro w
    have hs : Summable (fun u => |κ (i + m) u|) := by
      simpa only [convKer, sub_zero, Real.norm_eq_abs] using
        (ObsFold.conv_abs (hκ (i + m))).row 0
    change predChain (fun _ : ℕ => ordinaryGrid φ L) C i m (x + (L ^ m) • z) (w + z) *
      (ordinaryGrid φ L).pred (C (i + m)) (w + z) (Y + Z) = _
    have hp := DriftHighPrediction.prediction_translate hg hs (ht.cov (i + m)) w Y Z
    rw [ordinary_mat] at hp
    rw [ih, hp]

theorem grad_fold (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) n)
    (hg : (ordinaryGrid φ L).IsRegular A)
    (hκ : ∀ a, IsForm F (κ a)) (ht : IsFreeTower (fun _ : ℕ => ordinaryGrid φ L) κ C)
    (i m : ℕ) (hm : i + m ≤ n) (x : Lattice) (μ : Fin 2) (y : X.Grp (i + m)) :
    X.liftGradPred (fun _ : ℕ => ordinaryGrid φ L) C i m ((X.per i).proj x, μ) y =
      ∑' z : {z // (X.per (i + m)).proj z = y},
        gradRow (fun _ : ℕ => ordinaryGrid φ L) C i m x μ z := by
  classical
  let P := X.per i
  let Q := X.per (i + m)
  have hp (w : Lattice) :
      X.liftPred (fun _ : ℕ => ordinaryGrid φ L) C i m (P.proj w) y =
        ∑' z : {z // Q.proj z = y}, predChain (fun _ : ℕ => ordinaryGrid φ L) C i m w z :=
    DriftHighPrediction.fold_prediction_at_lift P Q (coarse_pow φ L X hX i m hm)
      (by simpa only [ordinary_mat] using prediction_shift hg hκ ht i m) w y
  rw [TorusChain.liftGradPred, Matrix.mul_apply]
  simp only [Matrix.of_apply, gradKer, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change X.liftPred (fun _ : ℕ => ordinaryGrid φ L) C i m (P.proj x + P.proj (unitStep μ)) y -
    X.liftPred (fun _ : ℕ => ordinaryGrid φ L) C i m (P.proj x) y = _
  rw [← map_add, hp, hp]
  have hs (w : Lattice) :
      Summable (fun z : {z // Q.proj z = y} =>
        predChain (fun _ : ℕ => ordinaryGrid φ L) C i m w z) :=
    ((chain_abs (fun _ => hg) ht i m).row w).of_norm.subtype _
  exact ((hs (x + unitStep μ)).tsum_sub (hs x)).symm

theorem grad_summable (hg : (ordinaryGrid φ L).IsRegular A)
    (ht : IsFreeTower (fun _ : ℕ => ordinaryGrid φ L) κ C)
    (i j : ℕ) (x : Lattice) (μ : Fin 2) :
    Summable (gradRow (fun _ : ℕ => ordinaryGrid φ L) C i j x μ) := by
  have hs (w : Lattice) := ((chain_abs (fun _ => hg) ht i j).row w).of_norm
  exact (hs (x + unitStep μ)).sub (hs x)

@[expose] def expFiber {G : Type} [AddCommGroup G] (T : Periods G) (c : ℝ) (b : G) : ℝ :=
  ∑' z : {z // T.proj z = b}, Real.exp (-c * euclNorm z)

theorem expFiber_sum {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    {c : ℝ} (hc : 0 < c) :
    ∑ b, expFiber T c b = DriftHighPrediction.latticeExpSum c := by
  let e := Equiv.sigmaFiberEquiv T.proj
  let f (u : Lattice) := Real.exp (-c * euclNorm u)
  have hs := e.summable_iff.mpr (DriftHighPrediction.lattice_exp_summable hc)
  have he := hs.tsum_sigma.symm.trans (e.tsum_eq f)
  simpa only [f, e, Equiv.sigmaFiberEquiv_apply, Function.comp_def, tsum_fintype,
    expFiber, DriftHighPrediction.latticeExpSum] using he

theorem folded_star_entry {G : Type} [AddCommGroup G] (T : Periods G) {c : ℝ}
    (hc : 0 < c) {z : Lattice} {f : Lattice → ℝ} {b : ℝ}
    (h : StarLe c z f b) (y : G) :
    |∑' v : {v // T.proj v = y}, f v| ≤ b * expFiber T c (y - T.proj z) := by
  let e : {v // T.proj v = y} ≃ {u // T.proj u = y - T.proj z} :=
    { toFun := fun v => ⟨v.val - z, by rw [map_sub, v.property]⟩
      invFun := fun u => ⟨u.val + z, by rw [map_add, u.property, sub_add_cancel]⟩
      left_inv := fun v => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun u => Subtype.ext (add_sub_cancel_right _ _) }
  let M (u : {u // T.proj u = y - T.proj z}) := Real.exp (-c * euclNorm u)
  have hs : Summable M := (DriftHighPrediction.lattice_exp_summable hc).subtype _
  have hm : Summable (fun v : {v // T.proj v = y} => b * M (e v)) :=
    e.summable_iff.mpr (hs.mul_left b)
  have hf (v : {v // T.proj v = y}) : |f v| ≤ b * M (e v) := star_abs_le h v
  have ha := hm.of_nonneg_of_le (fun v => abs_nonneg (f v.val)) hf
  calc
    _ ≤ ∑' v : {v // T.proj v = y}, |f v| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun v : {v // T.proj v = y} => f v)
          (by simpa only [Real.norm_eq_abs] using ha)
    _ ≤ ∑' v, b * M (e v) := ha.tsum_le_tsum hf hm
    _ = _ := by rw [e.tsum_eq (fun u => b * M u), tsum_mul_left]; rfl

end

end SigmaModel.LiftBandFine
