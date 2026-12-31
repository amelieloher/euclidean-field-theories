module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Proofs.Compact.Quartic.Quadratic
import SigmaModel.Proofs.Pred.ShortestLift.StripEntries
import SigmaModel.Proofs.Tools.Kernels.Folding
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Moves.ObservationSelectors.EnergyJets
import SigmaModel.Proofs.Moves.ObservationSelectors.EnergyVariation

/-!
# Uniform local Lipschitz bound for the level energies of a chain (P2:L3992–3995)

At every level, the kernel of the chain decays uniformly, by the strip bound against the
reference form. With the jets of the remainder this bounds the first derivatives of the
energy, hence its variation under short perturbations of finitely many spins.
-/

public section

namespace SigmaModel.DelInsertionImage

open Compact Stiff Del SigmaModel.Pred

private theorem fold_entry {R : ℕ} [NeZero R] {κ : Lattice → ℝ} {rate M : ℝ}
    (hr : 0 ≤ rate) (hs : Summable (fun x => Real.exp (rate * stepNorm x) * |κ x|))
    (hm : (∑' x, Real.exp (rate * stepNorm x) * |κ x|) ≤ M) (x y : Site R R) :
    |planeFold R (convKer κ) x y| ≤ M * Real.exp (-rate * siteDist x y) := by
  let T := Periods.square R R
  let e := Equiv.subRight (T.lift x)
  have hrow : Summable (fun z => Real.exp (rate * stepNorm (z - T.lift x)) *
      ‖convKer κ (T.lift x) z‖) ∧
      (∑' z, Real.exp (rate * stepNorm (z - T.lift x)) *
        ‖convKer κ (T.lift x) z‖) ≤ M := by
    simpa only [convKer, Real.norm_eq_abs, e, Equiv.subRight_apply, Function.comp_def]
      using And.intro (e.summable_iff.mpr hs) ((e.tsum_eq _).le.trans hm)
  have hd (z : Lattice) : rate * (siteDist x (T.proj z) : ℝ) ≤
      rate * (stepNorm (z - T.lift x) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hr
    exact_mod_cast Bg.PathGeometry.dist_le_of_reduce x (T.proj z) (z - T.lift x)
      (show T.proj (z - T.lift x) = T.proj z - x by rw [map_sub, T.proj_lift])
  obtain ⟨hs', hm'⟩ := Tools.fold_weighted_row_bound T.lift T.proj (convKer κ)
    (fun a b => stepNorm (b - a)) (fun a b => siteDist a b) x hd hrow
  have hy := (hs'.le_tsum y (fun z _ => by positivity)).trans hm'
  change Real.exp (rate * siteDist x y) * |planeFold R (convKer κ) x y| ≤ M at hy
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_comm _ _).le.trans hy

private theorem euclNorm_le_stepNorm (z : Lattice) : euclNorm z ≤ (stepNorm z : ℝ) := by
  have h : (stepNorm z : ℝ) = |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
    simp [stepNorm, Nat.cast_natAbs, Int.cast_abs]
  rw [h, euclNorm, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (z 0 : ℝ), sq_abs (z 1 : ℝ),
    mul_nonneg (abs_nonneg (z 0 : ℝ)) (abs_nonneg (z 1 : ℝ))]

private theorem stepNorm_le_two_euclNorm (z : Lattice) : (stepNorm z : ℝ) ≤ 2 * euclNorm z := by
  have h : (stepNorm z : ℝ) = |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
    simp [stepNorm, Nat.cast_natAbs, Int.cast_abs]
  have h0 : |(z 0 : ℝ)| ≤ euclNorm z :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h1 : |(z 1 : ℝ)| ≤ euclNorm z :=
    Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  linarith

/-- The kernels of all levels of a chain decay at a rate fixed by the rules. -/
theorem level_kernel_bound {L : ℕ} (r : Rules 3 L) (hr : r.Valid) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧ ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), r.ChainValid D →
      ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      ∀ x y, |D.K false i x y| ≤ B * Real.exp (-a * siteDist x y) := by
  obtain ⟨-, hL, -, -, -, hh, hCL, -, -, hα, hA, hE, hcK, -⟩ := hr
  obtain ⟨C, hC, hc⟩ := CutStripEntries.proof r.h (r.h / 2) (half_pos hh) (half_lt_self hh)
  set ρ := min (r.h / 4) (r.F.rate / 4) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith [r.F.rate_pos])
  set B₁ := C * r.CL + max r.F.upper 0 with hB₁def
  have hB₁ : 0 < B₁ := add_pos_of_pos_of_nonneg (mul_pos hC hCL) (le_max_right _ _)
  set S := DriftHighPrediction.latticeExpSum ρ with hSdef
  have hS : 0 < S := DriftHighPrediction.latticeExpSum_pos hρ
  refine ⟨r.A * (1 + r.E) + B₁ * S, min r.cK ρ, by positivity, lt_min hcK hρ, ?_⟩
  intro H β R hs D hD i
  let _ := (r.schedule H β R).levelNeZero hs false i
  intro x y
  have hlb := hD.2.1 i
  obtain ⟨hform, hs₀, hs₁, -, hsymm, hstrip⟩ := hlb.2.2.1
  have hsb := hlb.2.2.2.2.1 x y
  have hb : 1 ≤ D.b i.val :=
    hs.2.2.2.2.1.trans (hD.2.2.2.1.2.2.1 i.val (by omega))
  set κ := D.κ i with hκ
  set κ₀ := r.κ₀ i.val with hκ₀
  have hturn (z : Lattice) : quarterTurn (quarterTurn z) = -z := by
    ext k; fin_cases k <;> simp [quarterTurn]
  have heven (z : Lattice) : κ (-z) = κ z := by
    rw [← hturn, (hsymm _).1, (hsymm _).1]
  have heven₀ (z : Lattice) : κ₀ (-z) = κ₀ z := by
    rw [← hturn, hform.turn, hform.turn]
  have hsd : Summable (fun z => |(κ - κ₀) z| * Real.exp (r.h * stepNorm z)) := by
    refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (hs₁.add hs₀)
    rw [Pi.sub_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_nonneg _)
  have hdiff := (hc (κ - κ₀) r.CL hCL.le (fun z => by simp [heven, heven₀]) hsd
    (hstrip.trans (ENNReal.ofReal_le_ofReal (div_le_self hCL.le hb)))).1
  have hfree (z : Lattice) : |κ₀ z| ≤ max r.F.upper 0 * Real.exp (-(2 * ρ) * stepNorm z) := by
    have h1 := hform.decay {z}
    rw [Finset.sum_singleton] at h1
    have h2 : |κ₀ z| ≤ r.F.upper * Real.exp (-(r.F.rate * euclNorm z)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact h1
    refine h2.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_nonneg _) (le_max_right _ _))
    have h3 := mul_le_mul_of_nonneg_left (stepNorm_le_two_euclNorm z)
      (show 0 ≤ 2 * ρ by positivity)
    have h4 : 4 * ρ ≤ r.F.rate := by
      have := min_le_right (r.h / 4) (r.F.rate / 4)
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg
      ((z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2))
    change 4 * ρ * euclNorm z ≤ r.F.rate * euclNorm z at h5
    linarith
  have hκb (z : Lattice) : |κ z| ≤ B₁ * Real.exp (-(2 * ρ) * stepNorm z) := by
    have h1 : |κ z| ≤ |(κ - κ₀) z| + |κ₀ z| := by
      have := abs_add_le ((κ - κ₀) z) (κ₀ z)
      simpa using this
    have h2 : Real.exp (-(r.h / 2) * stepNorm z) ≤ Real.exp (-(2 * ρ) * stepNorm z) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have := min_le_left (r.h / 4) (r.F.rate / 4)
      linarith
    rw [hB₁def, add_mul]
    exact h1.trans (add_le_add ((hdiff z).trans
      (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le hCL.le))) (hfree z))
  have hle (z : Lattice) : Real.exp (ρ * stepNorm z) * |κ z| ≤
      B₁ * Real.exp (-ρ * euclNorm z) := by
    refine (mul_le_mul_of_nonneg_left (hκb z) (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB₁.le
    have := mul_le_mul_of_nonneg_left (euclNorm_le_stepNorm z) hρ.le
    linarith
  have hsum := (DriftHighPrediction.lattice_exp_summable hρ).mul_left B₁
  have hsκ : Summable (fun z => Real.exp (ρ * stepNorm z) * |κ z|) :=
    Summable.of_nonneg_of_le (fun z => by positivity) hle hsum
  have hmass : (∑' z, Real.exp (ρ * stepNorm z) * |κ z|) ≤ B₁ * S := by
    refine (hsκ.tsum_le_tsum hle hsum).trans_eq ?_
    rw [tsum_mul_left]
    rfl
  have hbar := fold_entry hρ.le hsκ hmass x y
  have hw : stripWeight L r.α r.E x ≤ 1 + r.E := by
    have h1 : Real.exp (-r.α * cutDistance x / L) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _))
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _)
    have h2 : Real.exp (-r.α * cutDistance x) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _))
    exact add_le_add h1 (mul_le_of_le_one_right hE.le h2)
  have hw0 : 0 ≤ stripWeight L r.α r.E x :=
    add_nonneg (Real.exp_nonneg _) (mul_nonneg hE.le (Real.exp_nonneg _))
  have hAL : r.A / (L : ℝ) ≤ r.A :=
    div_le_self hA.le (by exact_mod_cast (by omega : 1 ≤ L))
  have hsb' : |D.K false i x y - planeFold _ (convKer κ) x y| ≤
      r.A * (1 + r.E) * Real.exp (-r.cK * siteDist x y) :=
    hsb.trans (mul_le_mul_of_nonneg_right (mul_le_mul hAL hw hw0 hA.le) (Real.exp_nonneg _))
  have hrate (c : ℝ) (hc' : min r.cK ρ ≤ c) :
      Real.exp (-c * siteDist x y) ≤ Real.exp (-(min r.cK ρ) * siteDist x y) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc') (Nat.cast_nonneg _))
  have htri := abs_add_le (D.K false i x y - planeFold _ (convKer κ) x y)
    (planeFold _ (convKer κ) x y)
  rw [sub_add_cancel] at htri
  rw [add_mul]
  exact htri.trans (add_le_add
    (hsb'.trans (mul_le_mul_of_nonneg_left (hrate _ (min_le_left _ _)) (by positivity)))
    (hbar.trans (mul_le_mul_of_nonneg_left (hrate _ (min_le_right _ _))
      (mul_nonneg hB₁.le hS.le))))

private theorem remainder_of_step {R n : ℕ} [NeZero R] {τ rate b M' p : ℝ}
    {M : ℕ → ℝ} {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : StepRegular τ rate b M M' p U K) :
    IsRegularEnergy τ (max (max (M 4) M') 1) rate (remainder K U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [CompactQuartic.remainder_extension]
    exact h.1.sub (CompactQuartic.quadratic_smooth K)
  · intro a q hq
    rw [remainder, h.2.1 a q hq, CompactQuartic.quadratic_invariant]
    rfl
  · intro q hq m h₁ h₄ I v hv
    have hj := (h.2.2.2 m h₁ (by omega) I v hv q hq).1
    rw [max_eq_left h₄] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_nonneg _))
  · intro q hq q' hq' m h₁ h₃ I v hv j s hs
    have hj := (h.2.2.2 m h₁ (by omega) I v hv q hq).2 q' hq' j s hs
    rw [ite_eq_left (by omega : m < 8), mul_comm] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_nonneg _))

private theorem sub_negative_quadratic {R n : ℕ} [NeZero R] (U : Config (Site R R) n → ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) :
    remainder (-K) (remainder K U) = U := by
  funext q
  simp only [remainder, spinQuadratic, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The compact energy of every level is Lipschitz under short perturbations of finitely
many spins, with a constant fixed by the rules. -/
theorem level_energy_lipschitz {L : ℕ} (r : Rules 3 L) (hr : r.Valid) :
    ∃ K : ℝ, 0 < K ∧ ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), r.ChainValid D →
      ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      ∀ (q q' : Config ((r.schedule H β R).LevelSite false i) 3)
        (A : Finset ((r.schedule H β R).LevelSite false i)),
      q ∈ chart r.t.τ → (∀ x ∉ A, q' x = q x) →
      (∀ e : Bond ((r.schedule H β R).sideAt false i), e.1 ∈ A ∨ e.tip ∈ A →
        chord q e ≤ r.t.τ / 2) →
      ∀ ε : ℝ, 0 ≤ ε → ε < r.t.τ / 8 → ε ≤ 1 / 2 → (∀ x, ‖(q' x : Amb 3) - q x‖ ≤ ε) →
      |spinEnergy r.t ((D.laws false).U i) q' - spinEnergy r.t ((D.laws false).U i) q| ≤
        K * A.card * ε := by
  obtain ⟨B, a, hB, ha, hker⟩ := level_kernel_bound r hr
  obtain ⟨-, -, -, -, ht, -, -, hcsp, -⟩ := hr
  have hM : 0 < max (max (r.M 4) r.M') 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨B₂, a₂, hB₂, ha₂, hreg⟩ :=
    CompactQuartic.remainder_regular 3 hM hcsp hB (half_pos ha)
  obtain ⟨J, hJ, hjets⟩ :=
    CompactObservationSelectors.spinEnergy_chart_jets le_rfl r.t ht hB₂ ha₂ 1
  obtain ⟨Kl, hKl, hlip⟩ := CompactObservationSelectors.chartEnergy_local_lipschitz 3
  refine ⟨J * Kl + 1, by positivity, ?_⟩
  intro H β R hs D hD i
  let _ := (r.schedule H β R).levelNeZero hs false i
  intro q q' A hq hfix hch ε hε hτ hhalf hdist
  have key : ∀ (U : Config (Site ((r.schedule H β R).sideAt false i)
        ((r.schedule H β R).sideAt false i)) 3 → ℝ) (K : Matrix _ _ ℝ),
      StepRegular r.t.τ r.csp (D.b i.val) r.M r.M' r.power U K →
      (∀ x y, |K x y| ≤ B * Real.exp (-a * siteDist x y)) →
      |spinEnergy r.t U q' - spinEnergy r.t U q| ≤ J * A.card * (Kl * ε) := by
    intro U K hstep hK
    have hrem := remainder_of_step hstep
    have hU : IsRegularEnergy r.t.τ B₂ a₂ U := by
      have h := hreg _ r.t.τ (remainder K U) (-K) hrem (fun x y => by
        rw [Matrix.neg_apply, abs_neg, show -2 * (a / 2) * (siteDist x y : ℝ) =
          -a * siteDist x y by ring]
        exact hK x y)
      rwa [sub_negative_quadratic] at h
    have hside : 3 ≤ (r.schedule H β R).sideAt false i :=
      hs.2.2.2.2.2.2.2.2.1 false i (by omega)
    obtain ⟨hsm, hj⟩ := hjets _ hside U hU
    simp only [one_mul] at hsm hj
    exact hlip _ r.t.τ J (spinEnergy r.t U) hsm
      (fun q hq I v hv => hj q hq 1 le_rfl (by omega) I v hv)
      q q' A hq hfix hch ε hε hτ hhalf hdist
  have h := key _ _ ((hD.2.1 i).1 false).1 (hker H β R hs D hD i)
  refine h.trans ?_
  have : (0 : ℝ) ≤ A.card * ε := by positivity
  nlinarith

end SigmaModel.DelInsertionImage
