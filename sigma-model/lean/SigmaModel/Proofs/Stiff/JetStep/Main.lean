module

public import SigmaModel.Proofs.Stiff.JetStep.Degenerate
public import SigmaModel.Proofs.Stiff.JetStep.Higher
public import SigmaModel.Proofs.Stiff.JetStep.Period
public import SigmaModel.Proofs.Stiff.JetStep.PoleJet
public import SigmaModel.Proofs.Drift.HighPrediction.Closed.DriftHighPrediction
public import SigmaModel.Proofs.Pred.FinitePrecision.EqualGeometry
public import SigmaModel.Statements.Stiff.Reference

/-!
# `ReferenceJetStep`

P2:L3016–3023, with the estimates of L2975–3015. The constants are fixed, the finite output
is read through the pole jets, and the instance results give the six conclusions. The only
open input is `CompactFiniteMapRegularity`.

The statement assumes neither `tests.Valid` nor `0 < tests.τ`. For `τ ≤ 0` the output energy
vanishes, so the Schur kernel would be negligible, which contradicts ellipticity.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Compact SigmaModel.Stiff

private theorem isDriftScalar_mono_eps {F : FormClass} {h ε ε' : ℝ} {κ : Lattice → ℝ}
    (hε : ε ≤ ε') (hκ : IsDriftScalar F h ε κ) : IsDriftScalar F h ε' κ := by
  obtain ⟨h1, h2, h3, κ₀, hF, h4, h5⟩ := hκ
  exact ⟨h1, h2, h3, κ₀, hF, h4, h5.trans (ENNReal.ofReal_le_ofReal hε)⟩

section Constants

variable {φ : ℝ → ℝ} {F : FormClass} {d L : ℕ} [NeZero L]

/-- The constant of the strip bound in the degenerate chart. -/
private def Mdeg (E : Setting φ F d L) : ℝ :=
  E.Creg + E.AS * E.Creg * latticeMass (E.h / 4)

/-- The constant of the conclusions. -/
private def total (E : Setting φ F d L) : ℝ :=
  Instance.C₃ E + (Instance.K₄ E + 2 * E.AS * E.B) + Instance.C₅ E + Instance.C₆ E + 1

/-- The largest coupling. -/
private def small (E : Setting φ F d L) : ℝ :=
  min E.ts (min (1 / (8 * Instance.K₄ E + 8)) (min (1 / (8 * Instance.K₅ E + 8))
    (min (3 * F.lower / (Mdeg E * latticeMass (E.h / 4) + 1)) (1 / 2))))

private theorem Mdeg_nonneg (E : Setting φ F d L) : 0 ≤ Mdeg E :=
  add_nonneg E.hCreg.le
    (mul_nonneg (mul_nonneg E.hAS.le E.hCreg.le) (latticeMass_nonneg _))

private theorem C₃_nonneg (E : Setting φ F d L) : 0 ≤ Instance.C₃ E := by
  have := E.hB.le
  have := E.hAS.le
  have := Instance.Kl_nonneg E
  unfold Instance.C₃
  positivity

private theorem le_total (E : Setting φ F d L) :
    Instance.C₃ E ≤ total E ∧ Instance.K₄ E + 2 * E.AS * E.B ≤ total E ∧
      Instance.C₅ E ≤ total E ∧ Instance.C₆ E ≤ total E ∧ 0 < total E := by
  have h1 := C₃_nonneg E
  have h2 : 0 ≤ Instance.K₄ E + 2 * E.AS * E.B :=
    add_nonneg (Instance.K₄_nonneg E)
      (mul_nonneg (mul_nonneg zero_le_two E.hAS.le) E.hB.le)
  have h3 := Instance.C₅_nonneg E
  have h4 := Instance.C₆_nonneg E
  unfold total
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem small_pos (E : Setting φ F d L) : 0 < small E := by
  have h1 := Instance.K₄_nonneg E
  have h2 := Instance.K₅_nonneg E
  have h3 : 0 ≤ Mdeg E * latticeMass (E.h / 4) :=
    mul_nonneg (Mdeg_nonneg E) (latticeMass_nonneg _)
  have h4 := F.lower_pos
  unfold small
  refine lt_min E.ts_pos (lt_min ?_ (lt_min ?_ (lt_min ?_ (by norm_num))))
  · exact div_pos one_pos (by linarith)
  · exact div_pos one_pos (by linarith)
  · exact div_pos (by linarith) (by linarith)

private theorem small_lt_one (E : Setting φ F d L) : small E < 1 := by
  have h : small E ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  linarith

private theorem small_bounds (E : Setting φ F d L) {t : ℝ} (ht : t ≤ small E) :
    t ≤ E.ts ∧ Instance.K₄ E * t ≤ 1 / 8 ∧ Instance.K₅ E * t ≤ 1 / 8 ∧
      (0 < t → t * (Mdeg E * latticeMass (E.h / 4)) < 3 * F.lower) := by
  unfold small at ht
  simp only [le_min_iff] at ht
  obtain ⟨h1, h2, h3, h4, _⟩ := ht
  have k4 := Instance.K₄_nonneg E
  have k5 := Instance.K₅_nonneg E
  have hm : 0 ≤ Mdeg E * latticeMass (E.h / 4) :=
    mul_nonneg (Mdeg_nonneg E) (latticeMass_nonneg _)
  rw [le_div_iff₀ (by linarith)] at h2 h3 h4
  refine ⟨h1, ?_, ?_, fun h0 => ?_⟩
  · rcases le_or_gt 0 t with h0 | h0
    · linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos k4 h0.le).trans (by norm_num)
  · rcases le_or_gt 0 t with h0 | h0
    · linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos k5 h0.le).trans (by norm_num)
  · linarith

/-- A negligible Schur kernel of a kernel near a form is impossible for small coupling. -/
private theorem degenerate_case (E : Setting φ F d L) (hd : 0 < d)
    {κ₀ : ℕ → Lattice → ℝ} {polys : ℕ → PolyCoef} {T : ℕ → DriftSeries d Lattice}
    {M : ℕ → ℝ → DriftTensors d Lattice} {α ζ : ℕ → ℝ}
    (traj : IsDriftMapTrajectory φ L κ₀ polys T M α ζ) (form : ∀ j, IsForm F (κ₀ j))
    (i : ℕ) (S : ScalarSeries (T i) E.H E.B) {t : ℝ} (ht : 0 < t)
    {s : ℕ} [NeZero s] (hs : 3 ≤ s) {κ : Lattice → ℝ} (hκ : IsDriftScalar F E.h E.ε κ)
    (near : StripLe E.h (κ - κ₀ i) (E.Creg * t)) {C : Lattice → Lattice → ℝ}
    (cov : (ordinaryGrid φ L).IsCovariance κ C)
    (hG : ∀ y : Site s s, |planeFold s (convKer ((ordinaryGrid φ L).nextForm C)) 0 y| ≤
      E.Creg * t * Real.exp (-E.a * siteDist 0 y)) :
    3 * F.lower ≤ Mdeg E * t * latticeMass (E.h / 4) := by
  have hh := E.hh
  have hz : S.k 0 = κ₀ i := by
    have h1 := (traj i).2.1
    rw [S.eq 0] at h1
    funext y
    have h2 := congrFun (congrFun h1 0) y
    simpa [convKer] using h2
  have h0 : IsDriftScalar F E.h E.ε (κ₀ i) := by
    have hat : S.at_ 0 = κ₀ i := by
      rw [← hz]
      funext x
      simp [ScalarSeries.at_]
    rw [← hat]
    have hε : 0 ≤ E.ε := (mul_nonneg E.hCreg.le E.ts_pos.le).trans E.ts_Creg
    exact S.isScalar (hz ▸ form i) E.hh.le E.h_le_H (by simp) (by simpa using hε)
  obtain ⟨C₀, hC₀, hsm, heven, _⟩ := E.fold _ h0
  have hN₀ : Summable fun x => |(ordinaryGrid φ L).nextForm C₀ x| := by
    refine hsm.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two E.hcF) (Real.sqrt_nonneg _)))
  have hz₀ : (ordinaryGrid φ L).nextForm C₀ = κ₀ (i + 1) :=
    next_zero hd E.regular traj i (DriftMapFold.scalar_abs_summable E.hh.le h0) hC₀ heven hN₀
  have hdiff := (E.next_strip hκ h0 cov hC₀ near).1
  rw [hz₀] at hdiff
  have hsch := E.schur hκ cov s
  set N := (ordinaryGrid φ L).nextForm C with hN
  have hdeven (x : Lattice) : (N - κ₀ (i + 1)) (-x) = (N - κ₀ (i + 1)) x := by
    have h1 := hsch.even x
    have h2 := heven x
    rw [hz₀] at h2
    simp only [Pi.sub_apply, h2]
    exact congrArg (· - κ₀ (i + 1) x) h1
  have hmat : MatrixLe (planeFold s (convKer (N - κ₀ (i + 1)))) (E.h / 4)
      (E.AS * (E.Creg * t) * latticeMass (E.h / 4)) := by
    have h1 := matrixLe_planeFold (s := s) (ρ := E.h / 4) (r := E.h / 2) (by linarith)
      (by linarith) hdiff.nonneg (hdiff.entry E.hh hdeven)
    rwa [show E.h / 2 - E.h / 4 = E.h / 4 by ring] at h1
  refine symbol_le_of_fold (s := s) hs (form (i + 1)) (ρ := E.h / 4) (by linarith)
    (mul_nonneg (Mdeg_nonneg E) ht.le) fun y => ?_
  have hfold : planeFold s (convKer (κ₀ (i + 1))) =
      planeFold s (convKer N) - planeFold s (convKer (N - κ₀ (i + 1))) := by
    have h := planeFold_conv_sub (s := s) hsch.summable (hdiff.abs_summable E.hh.le)
    rw [sub_sub_cancel] at h
    exact h
  rw [hfold, Matrix.sub_apply]
  refine (abs_sub _ _).trans ?_
  have hρa : E.h / 4 ≤ E.a := by
    have := E.rateA.1
    linarith
  have hexp : Real.exp (-E.a * siteDist (0 : Site s s) y) ≤
      Real.exp (-(E.h / 4) * siteDist (0 : Site s s) y) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hρa (Nat.cast_nonneg _))
  have h1 := (hG y).trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg E.hCreg.le ht.le))
  refine (add_le_add h1 (hmat 0 y)).trans_eq ?_
  unfold Mdeg
  ring

/-- The six conclusions at one observation. -/
private theorem at_square (E : Setting φ F d L) (hd : 2 ≤ d)
    (κ₀ : ℕ → Lattice → ℝ) (polys : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
    (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ)
    (traj : IsDriftMapTrajectory φ L κ₀ polys T M α ζ)
    (hser : ∀ j, IsForm F (κ₀ j) ∧ IsDriftJetLocal E.H (T j) ∧
      driftSeriesNorm E.H (T j) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal E.B ∧ |α j| + |ζ j| ≤ E.B)
    (i : ℕ) (g : Grid) (hg : g.Legal) (hgL : g.L = L) (hgr : g.remainder = 0)
    (D : ConditionalData g d) (hDφ : D.φ = φ) (hb : 0 < D.b) (ht₀ : D.b⁻¹ ≤ small E)
    {κ : Lattice → ℝ} (href : ReferenceBound F E.h E.Creg D.b κ (κ₀ i))
    (hK : D.incoming.K = planeFold g.fine (convKer κ))
    {e₂ e₄ e₆ : ℝ} (he₂ : 0 ≤ e₂) (he₄ : 0 ≤ e₄) (he₆ : 0 ≤ e₆)
    (he₂1 : e₂ ≤ 1) (he₄1 : e₄ ≤ 1) (he₆1 : e₆ ≤ 1)
    (hstrip : driftStripNorm (fun y => κ y - ((T i).eval D.b⁻¹).K 0 y) E.h ≤
      ENNReal.ofReal e₂)
    (haff : driftAffine κ = 1 ∨ e₂ ≤ E.B * D.b⁻¹ ^ (5 / 2 : ℝ))
    (htens : ∀ m : ℕ, m = 4 ∨ m = 6 →
      driftTensorNorm (fun x y => (siteDist x y : ℝ)) E.h₁
        (D.tensors.entry m - (((T i).eval D.b⁻¹).fold
          (Periods.square g.fine g.fine)).entry m) ≤
          ENNReal.ofReal (if m = 4 then e₄ else e₆))
    (hexp : Real.exp (-E.cP * g.coarse) ≤ D.b⁻¹ ^ 2)
    {C Cstar : Lattice → Lattice → ℝ} (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hCstar : (ordinaryGrid φ L).IsCovariance (((T i).eval D.b⁻¹).K 0) Cstar)
    (W : Lattice → ℝ)
    (hW : W = fun y => driftCoupling (α i) (ζ i) D.b⁻¹ *
        ((T (i + 1)).eval (D.b⁻¹ / driftCoupling (α i) (ζ i) D.b⁻¹)).K 0 y +
      (ordinaryGrid φ L).nextForm C y - (ordinaryGrid φ L).nextForm Cstar y)
    {θ : ℝ} (hθ : 1 / 2 ≤ θ) {K' : Matrix g.Y g.Y ℝ}
    (hUsm : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hUsym : ReferenceSymmetry D.tests.τ D.incoming.U)
    (hUrot : ∀ a : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig a q) = D.incoming.U q)
    (hout : D.outputRegular θ) (hOsym : ReferenceSymmetry D.tests.τ (D.output θ))
    (hUhess : IsScalarHessian D.incoming.U D.incoming.K)
    (hOhess : IsScalarHessian (D.output θ) K')
    (hjet : RegularJetErrors D θ E.Creg E.a K')
    (kplus : Lattice → ℝ) (hk : kplus = referenceLift g.coarse W (θ • K'))
    (hθk : θ = driftAffine kplus) :
    driftAffine (fun y => kplus y / θ) = 1 ∧
    K' = planeFold g.coarse (convKer fun y => kplus y / θ) ∧
    driftStripNorm (fun y => θ * (kplus y / θ) - (ordinaryGrid φ L).nextForm C y) E.h ≤
      ENNReal.ofReal (total E * D.b⁻¹) ∧
    driftStripNorm (fun y => kplus y / θ - ((T (i + 1)).eval (D.b⁻¹ / θ)).K 0 y) E.h ≤
      ENNReal.ofReal (e₂ / 4 +
        total E * (D.b⁻¹ * e₄ + D.b⁻¹ ^ 2 * e₆ + D.b⁻¹ ^ (5 / 2 : ℝ))) ∧
    driftTensorNorm (fun x y => (siteDist x y : ℝ)) E.h₁
      (poleJet (D.output θ) - (((T (i + 1)).eval (D.b⁻¹ / θ)).fold
        (Periods.square g.coarse g.coarse)).F) ≤
      ENNReal.ofReal (e₄ / 4 + total E * (e₂ + D.b⁻¹ * e₆ + D.b⁻¹ ^ (3 / 2 : ℝ))) ∧
    driftTensorNorm (fun x y => (siteDist x y : ℝ)) E.h₁
      (poleJet (D.output θ) - (((T (i + 1)).eval (D.b⁻¹ / θ)).fold
        (Periods.square g.coarse g.coarse)).G) ≤
      ENNReal.ofReal (e₆ / 4 + total E * (e₂ + e₄ + D.b⁻¹ ^ (1 / 2 : ℝ))) := by
  obtain ⟨gL, fine, coarse, hf, hc⟩ := g
  change gL = L at hgL
  subst gL
  have hfine : fine = L * coarse := by
    have h1 : L * coarse ≤ fine := hg.2.2.1
    have h2 : fine - L * coarse = 0 := hgr
    omega
  subst fine
  have : NeZero coarse := hc
  have hs : 3 ≤ coarse := hg.1
  have hd0 : 0 < d := by omega
  have ht : 0 < D.b⁻¹ := inv_pos.mpr hb
  obtain ⟨hts, hsmall₄, hsmall₅, hsmalldeg⟩ := small_bounds E ht₀
  have ht1 : D.b⁻¹ ≤ 1 := hts.trans (E.ts_eighth.trans (by norm_num))
  have habs : |D.b⁻¹| ≤ 1 := (abs_of_pos ht).trans_le ht1
  obtain ⟨S⟩ := scalarSeries_exists E.hB.le (hser i).2.1 (hser i).2.2.1 (traj i).2.2.1
    (traj i).2.2.2.1 (traj i).2.2.2.2.1
  obtain ⟨S'⟩ := scalarSeries_exists E.hB.le (hser (i + 1)).2.1 (hser (i + 1)).2.2.1
    (traj (i + 1)).2.2.1 (traj (i + 1)).2.2.2.1 (traj (i + 1)).2.2.2.2.1
  obtain ⟨hF₀, hs₀, hsκ, hz, hturn, hnear⟩ := href
  have near : StripLe E.h (κ - κ₀ i) (E.Creg * D.b⁻¹) := by
    refine stripLe_of_norm ?_ (mul_nonneg E.hCreg.le ht.le)
      (hnear.trans_eq (by rw [div_eq_mul_inv]))
    refine (hsκ.add hs₀).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
  have hk0 : S.k 0 = κ₀ i := by
    have h1 := (traj i).2.1
    rw [S.eq 0] at h1
    funext y
    have h2 := congrFun (congrFun h1 0) y
    simpa [convKer] using h2
  have hκ₀ : StripLe E.h (κ₀ i) E.B := hk0 ▸ (S.strip 0).rate E.h_le_H
  have hκstrip : StripLe E.h κ (E.Creg * D.b⁻¹ + E.B) := by
    have h := near.add hκ₀
    rwa [sub_add_cancel] at h
  have hscalar : IsDriftScalar F E.h E.ε κ :=
    isDriftScalar_of hκstrip hκ₀ hz hturn hF₀ near
      ((mul_le_mul_of_nonneg_left hts E.hCreg.le).trans E.ts_Creg)
  have hS : ((T i).eval D.b⁻¹).K 0 = S.at_ D.b⁻¹ := S.eval_origin _
  have hQ : Grid.Q ⟨L, L * coarse, coarse, hf, hc⟩ D.φ = stepAverage φ L coarse := by
    rw [hDφ]
    exact PredFinite.equal_Q hg hgr φ
  by_cases hτ : 0 < D.tests.τ
  swap
  · exfalso
    have hempty : (chart D.tests.τ :
        Set (Config (Site (L * coarse) (L * coarse)) (d + 1))) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun q hq => ?_
      have h1 := hq ((0, 0), 0)
      have h2 : (0 : ℝ) ≤ chord q ((0, 0), 0) := norm_nonneg _
      linarith
    have hzero : D.output θ = fun _ => 0 := by
      funext V
      unfold ConditionalData.output Grid.nextEnergy Grid.regularFactor
      have h : ∀ f : Config (Site (L * coarse) (L * coarse)) (d + 1) → ℝ,
          (∫ q in chart D.tests.τ, f q ∂productUnif (Site (L * coarse) (L * coarse)) (d + 1)) =
            0 := by
        intro f
        rw [hempty, MeasureTheory.setIntegral_empty]
      rw [h, Real.log_zero, neg_zero, zero_div]
    have hK0 : K' = 0 := by
      ext x y
      let v : Bg.SpinTangent (poleSpin d) :=
        ⟨transverse d (EuclideanSpace.single ⟨0, hd0⟩ 1),
          Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_pole_transverse _)⟩
      have h := hOhess (poleSpin d) x y v v
      rw [hzero] at h
      have h0 : normalizedExtension (fun _ : Config (Site coarse coarse) (d + 1) => (0 : ℝ)) =
          fun _ => 0 := by
        funext u
        unfold normalizedExtension
        split_ifs <;> rfl
      unfold jet at h
      rw [h0, iteratedFDeriv_fun_zero] at h
      have hv : inner ℝ (v : Amb (d + 1)) (v : Amb (d + 1)) = (1 : ℝ) := by
        change inner ℝ (transverse d _) (transverse d _) = (1 : ℝ)
        rw [inner_transverse, real_inner_self_eq_norm_sq]
        simp
      rw [hv, mul_one] at h
      exact h.symm
    have hG (y : Site coarse coarse) :
        |planeFold coarse (convKer ((ordinaryGrid φ L).nextForm C)) 0 y| ≤
          E.Creg * D.b⁻¹ * Real.exp (-E.a * siteDist 0 y) := by
      have h := hjet.2 0 y
      have hGS : GridSchur ⟨L, L * coarse, coarse, hf, hc⟩ D.φ D.incoming.K =
          planeFold coarse (convKer ((ordinaryGrid φ L).nextForm C)) := by
        unfold GridSchur Grid.P Grid.C Grid.A
        rw [hQ, hK, ← Matrix.mul_assoc]
        exact (E.schur hscalar hC coarse).schur
      rw [hK0, smul_zero, hGS, zero_sub] at h
      refine le_trans (le_of_eq ?_) (h.trans_eq (by rw [div_eq_mul_inv]))
      exact (abs_neg _).symm
    have h := degenerate_case E hd0 traj (fun j => (hser j).1) i S ht hs hscalar near hC hG
    have h2 := hsmalldeg ht
    linarith
  · have hsub : (chart D.tests.τ : Set (Config (Site coarse coarse) (d + 1))) ⊆
        chart (2 * D.tests.τ) := fun q hq e => (hq e).trans (by linarith)
    have hOsm : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (D.output θ))
        (ambientChart (chart D.tests.τ)) :=
      hout.2.mono fun v ⟨h0, hm⟩ => ⟨h0, hsub hm⟩
    have hclose (m : ℕ) (hm : m = 4 ∨ m = 6) := htens m hm
    have hrate := E.h'_le_h₁
    have htF : TensorLe (D.tensors.F - (((T i).eval D.b⁻¹).fold
        (Periods.square (L * coarse) (L * coarse))).F) E.h' e₄ :=
      (tensorLe_of_graph E.hh₁.le he₄ (hclose 4 (Or.inl rfl))).mono he₄ hrate le_rfl
    have htG : TensorLe (D.tensors.G - (((T i).eval D.b⁻¹).fold
        (Periods.square (L * coarse) (L * coarse))).G) E.h' e₆ :=
      (tensorLe_of_graph E.hh₁.le he₆ (hclose 6 (Or.inr rfl))).mono he₆ hrate le_rfl
    have hcl : StripLe E.h (κ - S.at_ D.b⁻¹) e₂ := by
      refine stripLe_of_norm ?_ he₂ (hS ▸ hstrip)
      refine (hκstrip.summable.add ((S.strip_at habs).rate E.h_le_H).summable).of_nonneg_of_le
        (fun _ => by positivity) fun x => ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
    let I : Instance E :=
      { s := coarse
        hs := hs
        κ₀ := κ₀
        polys := polys
        T := T
        M := M
        α := α
        ζ := ζ
        traj := traj
        form := fun j => (hser j).1
        loc := fun j => (hser j).2.1
        size := fun j => (hser j).2.2.1
        coef := fun j => (hser j).2.2.2
        i := i
        t := D.b⁻¹
        ht := ht
        ht_le := hts
        hexp := hexp
        S := S
        S' := S'
        κ := κ
        near := near
        total := hz
        turn := hturn
        e₂ := e₂
        e₄ := e₄
        e₆ := e₆
        e₄0 := he₄
        e₆0 := he₆
        e₂1 := he₂1
        e₄1 := he₄1
        e₆1 := he₆1
        close := hcl
        affine := haff
        C := C
        Cstar := Cstar
        cov := hC
        covstar := hS ▸ hCstar
        V := D.tensors
        V_K := hK
        V_multiF := fun J => pole_multilinear D.incoming.U J
        V_multiG := fun J => pole_multilinear D.incoming.U J
        V_transF := fun x J w => pole_translate hτ hUsm hUsym x J w
        V_transG := fun x J w => pole_translate hτ hUsm hUsym x J w
        closeF := htF
        closeG := htG }
    have hjets (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) (e : ℝ) (he : e ≤ (8 - (m : ℝ)) / 2 - 1 / 4) :
        TensorLe ((fun J w => θ * (poleJet (D.output θ) : DriftTensor d (Site coarse coarse) m)
          J w) - driftFiniteMap (stepAverage φ L coarse) D.tensors D.b⁻¹ m) E.ρ
          (E.Creg * D.b⁻¹ ^ e) := by
      intro J w hw
      have h := hjet.1 m hm J w hw
      rw [pole_const_mul hτ hOsm θ, hQ] at h
      refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ E.hCreg.le) ?_
        (Real.exp_pos _).le (mul_nonneg E.hCreg.le (Real.rpow_nonneg ht.le _)))
      · rw [show -((8 : ℝ) - m) / 2 + 1 / 4 = -((8 - (m : ℝ)) / 2 - 1 / 4) by ring,
          Real.rpow_neg hb.le, ← Real.inv_rpow hb.le]
        exact Real.rpow_le_rpow_of_exponent_ge ht ht1 he
      · apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right E.ρ_le_a (Nat.cast_nonneg _))
    have hJ₂ : TensorLe ((fun J w => (θ • K') (J 0) (J 1) * inner ℝ (w 0) (w 1)) -
        driftFiniteMap (stepAverage φ L I.s) I.V I.t 2) E.ρ (E.Creg * I.t ^ (5 / 2 : ℝ)) := by
      have h := hjets 2 (Or.inl rfl) (5 / 2) (by norm_num)
      rw [pole_hessian hτ hOsm hOhess] at h
      intro J w hw
      refine le_of_eq_of_le (congrArg abs ?_) (h J w hw)
      simp only [Pi.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    have hKT (x y z : Site coarse coarse) : K' (x + z) (y + z) = K' x y := by
      let v : Amb d := EuclideanSpace.single ⟨0, hd0⟩ 1
      have h2 := pole_hessian (d := d) hτ hOsm hOhess
      have h := pole_translate (d := d) hτ hOsm hOsym z ![x, y] ![v, v]
      rw [h2] at h
      have hv : inner ℝ v v = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq]
        simp [v]
      change K' (z + x) (z + y) * inner ℝ v v = K' x y * inner ℝ v v at h
      rwa [hv, mul_one, mul_one, add_comm z x, add_comm z y] at h
    have hWI : W = I.W := by
      rw [hW]
      funext y
      rw [S'.eval_origin]
      rfl
    have hk' : kplus = fun y => I.W y +
        shortestLift I.s (θ • K' - planeFold I.s (convKer I.W)) 0 y := by
      rw [hk, hWI]
      rfl
    obtain ⟨hr, haffine, hKfold, h3, h4⟩ :=
      I.scalar_conclusions hd0 hθ (K' := K') hKT hJ₂ hk' hθk hsmall₄
    obtain ⟨h5, h6⟩ := I.higher_conclusions hd (pole_ward hτ hUsm hUrot hUhess)
      (fun J w σ => pole_symmetric hτ hUsm J w σ) (fun J w σ => pole_symmetric hτ hUsm J w σ)
      hθ hr (P₄ := poleJet (D.output θ)) (P₆ := poleJet (D.output θ))
      (hjets 4 (Or.inr (Or.inl rfl)) (3 / 2) (by norm_num))
      (hjets 6 (Or.inr (Or.inr rfl)) (1 / 2) (by norm_num)) hsmall₅
    obtain ⟨c3, c4, c5, c6, _⟩ := le_total E
    have t52 : 0 ≤ D.b⁻¹ ^ (5 / 2 : ℝ) := Real.rpow_nonneg ht.le _
    have t32 : 0 ≤ D.b⁻¹ ^ (3 / 2 : ℝ) := Real.rpow_nonneg ht.le _
    have t12 : 0 ≤ D.b⁻¹ ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
    refine ⟨haffine, hKfold, ?_, ?_, ?_, ?_⟩
    · exact h3.norm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right c3 ht.le))
    · have he : (fun y => kplus y / θ - ((T (i + 1)).eval (D.b⁻¹ / θ)).K 0 y) =
          fun y => kplus y / θ - S'.at_ (D.b⁻¹ / θ) y := by
        funext y
        rw [S'.eval_origin]
      rw [he]
      refine h4.norm.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right c4 ?_)))
      exact add_nonneg (add_nonneg (mul_nonneg ht.le he₄) (mul_nonneg (sq_nonneg _) he₆)) t52
    · refine (norm_graph_of_tensorLe E.hh₁.le E.h_lt_ρ.2.le h5).trans
        (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right c5 ?_)))
      exact add_nonneg (add_nonneg he₂ (mul_nonneg ht.le he₆)) t32
    · refine (norm_graph_of_tensorLe E.hh₁.le E.h_lt_ρ.2.le h6).trans
        (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right c6 ?_)))
      exact add_nonneg (add_nonneg he₂ he₄) t12

end Constants

/-- `ReferenceJetStep` from the regularity of the finite map. -/
theorem proof_of (hMap : CompactFiniteMapRegularity.Stmt) : ReferenceJetStep.Stmt := by
  intro φ hφ F d hd a ha
  obtain ⟨cL, hL0, hcL, hhL, _, hLip⟩ := hMap φ hφ F d hd
  obtain ⟨cH, hH0, hcH, hhH, hHigh⟩ := DriftHighPrediction.proof φ hφ F d hd
  obtain ⟨cP, hP0, hcP, hhP, _, hPer⟩ := period_estimate d hd φ hφ F
  obtain ⟨cS, hS0, hcS, hhS, hSchur⟩ := DriftSchurBounds.proof φ hφ F
  obtain ⟨cF, hF0, hcF, hhF, _, hFold⟩ :=
    DriftMapFold.folding_scalar_inputs DriftSchurBounds.proof φ hφ F
  have hrate := F.rate_pos
  let h₀ := min (F.rate / 8) (min (a / 16) (min (min (cL / 4) hL0) (min (min (cH / 4) hH0)
    (min (min (cP / 4) hP0) (min (min (cS / 4) hS0) hF0)))))
  have h₀pos : 0 < h₀ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (lt_min (by positivity) hhL)
      (lt_min (lt_min (by positivity) hhH) (lt_min (lt_min (by positivity) hhP)
        (lt_min (lt_min (by positivity) hhS) hhF)))))
  have h₀F : h₀ ≤ F.rate / 8 := min_le_left _ _
  have h₀a : h₀ ≤ a / 16 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨h₀, h₀pos, lt_min (by linarith) (by linarith), ?_⟩
  intro h h₁ hh hhs hh₁ hh₁s
  simp only [h₀, le_min_iff] at hhs hh₁s
  obtain ⟨_, ha16, ⟨hcL4, hhL0⟩, ⟨hcH4, hhH0⟩, ⟨hcP4, hhP0⟩, ⟨hcS4, hhS0⟩, hhF0⟩ := hhs
  obtain ⟨_, ha16', ⟨hcL4', hhL0'⟩, ⟨hcH4', _⟩, ⟨hcP4', hhP0'⟩, _, _⟩ := hh₁s
  have h'pos : 0 < min h₁ (h / 4) := lt_min hh₁ (by positivity)
  have h'1 : min h₁ (h / 4) ≤ h₁ := min_le_left _ _
  have Hpos : 0 < max h h₁ := hh.trans_le (le_max_left _ _)
  obtain ⟨εL, hεL, LL, hLL2, hL⟩ := hLip h (min h₁ (h / 4)) hh hhL0 h'pos (h'1.trans hhL0')
  obtain ⟨εH, AH, hεH, hAH, LH, hHi⟩ := hHigh (min h₁ (h / 4)) h'pos
    (le_trans (min_le_right _ _) (by linarith))
  obtain ⟨LP, hP⟩ := hPer (max h h₁) Hpos (max_le hhP0 hhP0')
  obtain ⟨εS, AS, hεS, hAS, LS, hSc⟩ := hSchur h hh hhS0
  obtain ⟨εF, AF, hεF, _, LF, hFo⟩ := hFold h hh hhF0
  let L₀ := max LL (max LH (max LP (max LS (max LF (⌈16 * AH⌉₊ + ⌈16 * AS⌉₊ + 2)))))
  have h2L₀ : 2 ≤ L₀ := hLL2.trans (le_max_left _ _)
  refine ⟨L₀, h2L₀, fun L hLge _ B Creg hB hCreg => ?_⟩
  have hLn := hLge
  simp only [L₀, ge_iff_le, max_le_iff] at hLn
  obtain ⟨hLLL, hLHL, hLPL, hLSL, hLFL, hLn⟩ := hLn
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hLpos
  have hBin : 0 < refMass (max h h₁) B + 1 := by
    have := refMass_nonneg (max h h₁) hB.le
    linarith
  obtain ⟨CL, hCL, hlip⟩ := hL L hLLL _ hBin
  obtain ⟨BH, hBH, hhigh⟩ := hHi L hLHL
  obtain ⟨CP, tP, hCP, htP, hper⟩ := hP L hLPL B hB
  obtain ⟨hs1, hs2⟩ := hSc L hLSL
  obtain ⟨ag, hreg, hfold⟩ := hFo L hLFL
  set ε := min εL (min εH (min εS εF)) with hε
  have hεpos : 0 < ε := lt_min hεL (lt_min hεH (lt_min hεS hεF))
  have hεL' : ε ≤ εL := min_le_left _ _
  have hεH' : ε ≤ εH := (min_le_right _ _).trans (min_le_left _ _)
  have hεS' : ε ≤ εS := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεF' : ε ≤ εF := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set ts := min tP (min (1 / 8) (min (ε / (Creg + 1)) (min (ε / (2 * B + 1))
    (1 / (8 * (B + 1)))))) with hts
  have htspos : 0 < ts :=
    lt_min htP (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))))
  have htsle : ts ≤ tP ∧ ts ≤ 1 / 8 ∧ ts ≤ ε / (Creg + 1) ∧ ts ≤ ε / (2 * B + 1) ∧
      ts ≤ 1 / (8 * (B + 1)) := by
    simp only [← le_min_iff]
    exact le_of_eq hts
  obtain ⟨t1, t2, t3, t4, t5⟩ := htsle
  rw [le_div_iff₀ (by positivity)] at t3 t4 t5
  have hsH : AH / L ≤ 1 / 16 := by
    have h1 : 16 * AH ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsS : AS / (L : ℝ) ^ 2 ≤ 1 / 16 := by
    have h1 : 16 * AS ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    have h2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := le_self_pow₀ hL1 two_ne_zero
    rw [div_le_iff₀ (by positivity)]
    linarith
  let E : Setting φ F d L :=
    { a := a, h := h, h₁ := h₁, B := B, Creg := Creg, cL := cL, cP := cP, cH := cH, cS := cS,
      cF := cF, ε := ε, CL := CL, CP := CP, tP := tP, ts := ts, AH := AH, BH := BH, AS := AS,
      AF := AF, ag := ag, hh := hh, hh₁ := hh₁, hB := hB, hCreg := hCreg, hcF := hcF.le,
      hCL := hCL, hCP := hCP, hBH := hBH, hAH := hAH.le, hAS := hAS,
      rateL := ⟨hcL4, hcL4'⟩, rateP := ⟨hcP4, hcP4'⟩, rateH := ⟨hcH4, hcH4'⟩,
      rateA := ⟨ha16, ha16'⟩, rateS := hcS4, ts_pos := htspos, ts_P := t1, ts_eighth := t2,
      ts_Creg := by linarith, ts_B := by linarith, ts_coupling := by linarith,
      smallH := hsH, smallS := hsS, regular := hreg,
      lip := fun κ κ' hκ hκ' s _ hs A A' hK hK' hU m hm =>
        hlip κ κ' (isDriftScalar_mono_eps hεL' hκ) (isDriftScalar_mono_eps hεL' hκ') s hs A A'
          hK hK' hU m hm,
      high := fun κ C hκ hC s _ T m hm hw hmul hsym =>
        (hhigh κ C (isDriftScalar_mono_eps hεH' hκ) hC).2 (Periods.square (L * s) (L * s))
          (Periods.square s s) (ObsFold.square_coarse φ L s) T m hm hw hmul hsym,
      period := fun κ polys T M α ζ hh htr i s _ hs m hm t ht htP =>
        hper κ polys T M α ζ hh htr i s hs m hm t ht htP,
      schurAff := fun κ hκ => by
        obtain ⟨C, h1, h2, h3, _⟩ := hs1 κ (isDriftScalar_mono_eps hεS' hκ)
        exact ⟨C, h1, h2, h3⟩,
      schurLip := fun κ κ' C C' hκ hκ' hC hC' =>
        hs2 κ κ' C C' (isDriftScalar_mono_eps hεS' hκ) (isDriftScalar_mono_eps hεS' hκ') hC hC',
      fold := fun κ hκ => hfold κ (isDriftScalar_mono_eps hεF' hκ) }
  refine ⟨total E, cP, small E, (le_total E).2.2.2.2, hcP, small_pos E, small_lt_one E, ?_⟩
  intro κ₀ polys T M α ζ traj hser i g hg hgL hgr D hDφ hb ht₀ t r κ href hK e₂ e₄ e₆ he₂ he₄
    he₆ he₂1 he₄1 he₆1 hstrip haff htens hexp C Cstar hC hCstar W θ hθ1 _ K' hUsm hUsym hUrot
    hout hOsym _ hUhess hOhess _ _ hjet kplus hθk κ' Tnext
  exact at_square E hd κ₀ polys T M α ζ traj hser i g hg hgL hgr D hDφ hb ht₀ href hK he₂ he₄
    he₆ he₂1 he₄1 he₆1 hstrip haff htens hexp hC hCstar W rfl hθ1 hUsm hUsym hUrot hout hOsym
    hUhess hOhess hjet kplus rfl hθk

end

end SigmaModel.ReferenceJetStep
