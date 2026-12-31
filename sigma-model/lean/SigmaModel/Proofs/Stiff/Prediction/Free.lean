module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
import SigmaModel.Proofs.Pred.ReferenceForm.Reference
import SigmaModel.Proofs.Pred.ReferenceForm.FoldEnergy

/-!
# The free kernel and the change of kernel for `UniformPrediction`

P2:L2363–2372, L2400–2404. The free kernel `κ₀` is a plane form with constants of the class
alone. The difference `fold κ - fold κ₀` has zero row sums, small exponentially decaying entries
and a small negative part relative to the Dirichlet form.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.FreeStep SigmaModel.PredReference
open scoped ENNReal

namespace SigmaModel.UniformPrediction

private theorem even_of_quarter {κ : Lattice → ℝ} (h : ∀ x, κ (quarterTurn x) = κ x)
    (x : Lattice) : κ (-x) = κ x :=
  even_of_turn h x

private theorem free_mass_zero {F : FormClass} {κ : Lattice → ℝ} (hk : IsForm F κ) :
    (∑' x, κ x) = 0 := by
  have H := hk.elliptic 0 (fun _ => by simp [Real.pi_pos.le])
  simp only [latticeSymbol, formSymbol, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.cos_zero, mul_one, sub_self, mul_zero] at H
  exact le_antisymm H.2 H.1

private theorem free_entry {F : FormClass} {κ : Lattice → ℝ} (hk : IsForm F κ) (z : Lattice) :
    |κ z| ≤ max 1 F.upper * Real.exp (-(F.rate / 2) * latticeSize z) := by
  have hb := hk.decay {z}
  simp only [Finset.sum_singleton] at hb
  have he : F.rate / 2 * latticeSize z ≤ F.rate * euclNorm z := by
    have hne := mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm z)
      (half_pos F.rate_pos).le
    linarith
  have hx : |κ z| * Real.exp (F.rate / 2 * latticeSize z) ≤ max 1 F.upper :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (abs_nonneg _)).trans
      (by rw [mul_comm]; exact hb.trans (le_max_right _ _))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hx

private theorem plane_laplace_scale (a : ℝ) (f : Lattice → ℝ)
    (hf : (Function.support f).Finite) :
    planeQuadratic (convKer (fun z => a * laplaceForm z)) f = a * planeDirichlet f := by
  classical
  have hs (x : Lattice) (hx : x ∉ hf.toFinset) : f x = 0 := by
    simpa [Function.mem_support] using hx
  rw [← planeLaplace_energy f hf, planeQuadratic_eq_sum _ _ _ hs,
    planeQuadratic_eq_sum _ _ _ hs]
  simp only [convKer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The plane form of a free kernel, with constants of the class only. -/
theorem free_planeForm (F : FormClass) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ κ : Lattice → ℝ, IsForm F κ →
      PlaneForm c B (F.rate / 8 / 2) (convKer κ) := by
  refine ⟨F.lower, max 1 F.upper, F.lower_pos, lt_max_of_lt_left one_pos, fun κ hk => ?_⟩
  have hr := F.rate_pos
  have heven := even_of_quarter hk.turn
  have hrate : 0 < F.rate / 2 := half_pos hr
  have hentry := free_entry hk
  have habs : Summable (fun x => |κ x|) := by
    refine abs_summable_of_decay hrate (B := max 1 F.upper) (by positivity) fun z => ?_
    rw [← latticeSize_eq_stepNorm]
    exact hentry z
  have hw : Summable (fun x => Real.exp (F.rate / 4 * latticeSize x) * |κ x|) := by
    have hd : Summable (fun x : Lattice =>
        max 1 F.upper * Real.exp (-(F.rate / 4) * euclNorm x)) :=
      (DriftMapRegularity.summable_exp_lattice (by positivity)).mul_left _
    refine hd.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    refine (mul_le_mul_of_nonneg_left (hentry x) (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left (euclNorm_le_latticeSize x)
      (by positivity : 0 ≤ F.rate / 4)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simpa only [convKer, neg_sub] using (heven (y - x)).symm
  · intro x
    have hs0 : HasSum κ 0 := by
      rw [← free_mass_zero hk]
      exact habs.of_abs.hasSum
    change HasSum (fun y => κ (y - x)) 0
    exact (Equiv.subRight x).hasSum_iff.mpr hs0
  · intro x y
    have h := hentry (y - x)
    rw [latticeSize_eq_stepNorm] at h
    have hsym : stepNorm (y - x) = stepNorm (x - y) := by
      simp only [stepNorm, Pi.sub_apply]
      omega
    rw [hsym] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro f hf
    have hlow := plane_compare (a := F.rate / 4) (by positivity) hw
      (DriftSchur.laplace_scaled_summable F.lower _) heven
      (DriftSchur.laplace_scaled_even F.lower)
      (fun p hp => by
        rw [DriftSchur.laplace_scaled_symbol]
        exact (hk.elliptic p hp).1) f hf
    have hup := plane_compare (a := F.rate / 4) (by positivity)
      (DriftSchur.laplace_scaled_summable (max 1 F.upper) _) hw
      (DriftSchur.laplace_scaled_even (max 1 F.upper)) heven
      (fun p hp => by
        rw [DriftSchur.laplace_scaled_symbol]
        refine (hk.elliptic p hp).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
        exact Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)]) f hf
    rw [plane_laplace_scale _ _ hf] at hlow hup
    exact ⟨hlow, hup⟩

/-- The plane facts on a reference pair which the torus estimates use. -/
structure Pair (κ κ₀ : Lattice → ℝ) (h δ : ℝ) : Prop where
  summable : Summable (fun x => |κ x| * Real.exp (h * latticeSize x))
  summable₀ : Summable (fun x => |κ₀ x| * Real.exp (h * latticeSize x))
  even : ∀ x, κ (-x) = κ x
  even₀ : ∀ x, κ₀ (-x) = κ₀ x
  mass : (∑' x, κ x) = 0
  mass₀ : (∑' x, κ₀ x) = 0
  entry : ∀ x, |(κ - κ₀) x| ≤ δ * Real.exp (-(h / 2) * stepNorm x)

theorem pair_of_reference {F : FormClass} {h C b : ℝ} {κ κ₀ : Lattice → ℝ}
    (hh : 0 < h) (hC : 0 ≤ C / b) (H : ReferenceBound F h C b κ κ₀) :
    Pair κ κ₀ h (C / b) := by
  obtain ⟨h₀, hs₀, hs, hz, ht, hn⟩ := H
  simp_rw [← latticeSize_eq_stepNorm] at hs₀ hs
  have htδ (x : Lattice) : (κ - κ₀) (quarterTurn x) = (κ - κ₀) x := by
    simp only [Pi.sub_apply, (ht x).1, h₀.turn]
  refine ⟨hs, hs₀, even_of_quarter (fun x => (ht x).1), even_of_quarter h₀.turn, hz,
    free_mass_zero h₀, fun x => ?_⟩
  rw [← latticeSize_eq_stepNorm]
  exact DriftSchur.stripKernelDecay hh hC (DriftSchur.weighted_sub hs hs₀)
    (even_of_quarter htδ) hn x

namespace Pair

variable {κ κ₀ : Lattice → ℝ} {h δ : ℝ}

theorem abs_summable (P : Pair κ κ₀ h δ) (hh : 0 ≤ h) : Summable (fun x => |κ x|) :=
  weighted_to_abs hh P.summable

theorem abs_summable₀ (P : Pair κ κ₀ h δ) (hh : 0 ≤ h) : Summable (fun x => |κ₀ x|) :=
  weighted_to_abs hh P.summable₀

/-- The change of the folded matrix is the folded change of the kernel. -/
theorem fold_sub (P : Pair κ κ₀ h δ) (hh : 0 ≤ h) (R : ℕ) [NeZero R] :
    planeFold R (convKer κ) - planeFold R (convKer κ₀) = planeFold R (convKer (κ - κ₀)) := by
  funext x y
  let T := Periods.square R R
  have h₁ := (conv_abs_row (P.abs_summable hh) (T.lift x)).of_abs.subtype
    (fun z => T.proj z = y)
  have h₂ := (conv_abs_row (P.abs_summable₀ hh) (T.lift x)).of_abs.subtype
    (fun z => T.proj z = y)
  exact (h₁.tsum_sub h₂).symm

theorem fold_symm {ψ : Lattice → ℝ} (he : ∀ x, ψ (-x) = ψ x) (R : ℕ) [NeZero R] :
    (planeFold R (convKer ψ)).transpose = planeFold R (convKer ψ) := by
  ext x y
  exact LiftChartBounds.fold_conv_symmetric (Periods.square R R) he y x

theorem fold_row {ψ : Lattice → ℝ} (hs : Summable (fun x => |ψ x|)) (h0 : (∑' x, ψ x) = 0)
    (R : ℕ) [NeZero R] (x : Site R R) : ∑ y, planeFold R (convKer ψ) x y = 0 := by
  have h := Tools.fold_conv_row_hasSum (Periods.square R R) hs x
  simpa only [planeFold, tsum_fintype, h0] using h.tsum_eq

private theorem symbol_sub (P : Pair κ κ₀ h δ) (hh : 0 ≤ h) (p : Fin 2 → ℝ) :
    formSymbol (κ - κ₀) p = formSymbol κ p - formSymbol κ₀ p := by
  have hs (k : Lattice → ℝ) (hk : Summable (fun x => |k x|)) :
      Summable (fun x => k x * Real.cos (∑ i, p i * (x i : ℝ))) := by
    apply Summable.of_norm
    refine hk.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq
      (mul_one _)
  simp only [formSymbol, Pi.sub_apply, sub_mul]
  exact (hs κ (P.abs_summable hh)).tsum_sub (hs κ₀ (P.abs_summable₀ hh))

/-- A relative bound of the symbols bounds the negative part of the folded change. -/
theorem fold_lower (P : Pair κ κ₀ h δ) (hh : 0 < h) {M : ℝ}
    (hM : ∀ p : Fin 2 → ℝ, (∀ j, |p j| ≤ Real.pi) →
      |formSymbol κ p - formSymbol κ₀ p| ≤ M * latticeSymbol p)
    (R : ℕ) [NeZero R] (f : Site R R → ℝ) :
    -M * dirichlet f ≤
      quadratic (planeFold R (convKer κ) - planeFold R (convKer κ₀)) f := by
  have hsum : Summable (fun x => |(κ - κ₀) x| * Real.exp (h * latticeSize x)) :=
    DriftSchur.weighted_sub P.summable P.summable₀
  have hlap : Summable (fun z => |laplaceForm z|) := by
    simpa using DriftSchur.laplace_scaled_summable 1 (fun _ => 1)
  rw [P.fold_sub hh.le, ← torusLaplace_energy f]
  refine fold_compare (weighted_to_abs hh.le hsum) hlap (fun u hu => ?_) f
  have he : ∀ x, (κ - κ₀) (-x) = (κ - κ₀) x := fun x => by
    simp only [Pi.sub_apply, P.even, P.even₀]
  have hlow := plane_compare hh (by simpa only [mul_comm] using hsum)
    (DriftSchur.laplace_scaled_summable (-M) _) he (DriftSchur.laplace_scaled_even (-M))
    (fun p hp => by
      rw [DriftSchur.laplace_scaled_symbol, P.symbol_sub hh.le, neg_mul]
      exact (abs_le.mp (hM p hp)).1) u hu
  rw [planeLaplace_energy u hu]
  rwa [plane_laplace_scale _ _ hu] at hlow

end Pair

end SigmaModel.UniformPrediction
