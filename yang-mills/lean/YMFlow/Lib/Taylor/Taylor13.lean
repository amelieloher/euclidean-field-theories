module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor11

/-!
# YMFlow.Lib.Taylor.Taylor13

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Jet`
- `YMFlow.M2.Proofs.CriticalField.LogExp`
- `YMFlow.M2.Proofs.CriticalField.Stat`
- `YMFlow.M2.Proofs.ExactStep.Curve`
- `YMFlow.M2.Proofs.Localisation.Smooth`
- `YMFlow.M2.Proofs.TreePolyN.Wexp`
- `YMFlow.M2.Proofs.Vertices.GSmooth`
- `YMFlow.M2.Proofs.BypartsP.Comp`
- `YMFlow.M2.Proofs.BypartsP.Piece`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter Set
open YMFlow
variable {N : ℕ}

/-- `exp A exp a exp(-b)` for `p = (b, A, a)`. -/
def m3 (N : ℕ) (p : Lie N × Lie N × Lie N) : YMFlow.Lib.SUChart.Mat N :=
  NormedSpace.exp p.2.1.mat * NormedSpace.exp p.2.2.mat * NormedSpace.exp (-p.1.mat)

theorem contDiff_m3 {n : WithTop ℕ∞} : ContDiff ℝ n (m3 N) := by
  unfold m3
  exact ((YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_fst.comp contDiff_snd))).mul
    (YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_snd.comp contDiff_snd)))).mul
    (YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_fst).neg)

theorem exp_mul_exp_neg (M : YMFlow.Lib.SUChart.Mat N) : NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl M)), add_neg_cancel,
    NormedSpace.exp_zero]

theorem m3_diag (b : Lie N) : m3 N (b, 0, b) = 1 := by
  unfold m3
  simp only [YMFlow.Lib.SUChart.mat_zero, NormedSpace.exp_zero, one_mul]
  exact exp_mul_exp_neg _

theorem m3_zero : m3 N 0 = 1 := by
  have := m3_diag (N := N) 0
  exact this

theorem eventually_M3 {L : YMFlow.Lib.SUChart.Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) :
    ∀ᶠ p in 𝓝 (0 : Lie N × Lie N × Lie N),
      expSU (L (m3 N p)) = expSU p.2.1 * expSU p.2.2 * expSU (-p.1) := by
  have ht : Tendsto (m3 N) (𝓝 0) (𝓝 1) := by
    have := (contDiff_m3 (N := N) (n := 0)).continuous.tendsto 0
    rwa [m3_zero] at this
  filter_upwards [ht.eventually hL, ht.eventually YMFlow.Lib.SUChart.eventually_expSU_lg] with p h1 h2
  rw [h1, h2 (expSU p.2.1 * expSU p.2.2 * expSU (-p.1)).2]
  rfl

/-- `Gc f S U₀ (A, a) = f(exp(A) exp(a) U₀)`, `A`, `a` fields on the links of `S`. -/
def Gc (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (U₀ : Field ℤ (SU N))
    (p : (S → Lie N) × (S → Lie N)) : ℝ :=
  f (expMul (extendZero S p.1) (expMul (extendZero S p.2) U₀))

/-- The linear part of `(A, a) ↦ (b, A_l, a_l)`. -/
def projL (S : Finset (Link ℤ)) (l : S) : (S → Lie N) × (S → Lie N) →L[ℝ] Lie N × Lie N × Lie N :=
  (0 : (S → Lie N) × (S → Lie N) →L[ℝ] Lie N).prod
    (((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem projL_apply (S : Finset (Link ℤ)) (l : S) (p : (S → Lie N) × (S → Lie N)) :
    projL S l p = (0, p.1 l, p.2 l) := rfl

theorem norm_projL_le (S : Finset (Link ℤ)) (l : S) : ‖projL (N := N) S l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [projL_apply, one_mul]
  simp only [Prod.norm_def, norm_zero]
  refine max_le (le_trans (norm_nonneg p.1) (le_max_left _ _)) (max_le ?_ ?_)
  · exact (norm_le_pi_norm p.1 l).trans (le_max_left _ _)
  · exact (norm_le_pi_norm p.2 l).trans (le_max_right _ _)

theorem norm_comp_affine_le {L : Lie N × Lie N × Lie N → Lie N} {i : ℕ} (hL : ContDiff ℝ i L)
    (S : Finset (Link ℤ)) (l : S) (c : Lie N × Lie N × Lie N) (x : (S → Lie N) × (S → Lie N)) :
    ‖iteratedFDeriv ℝ i (fun p => L (c + projL S l p)) x‖ ≤ ‖iteratedFDeriv ℝ i L (c + projL S l x)‖ := by
  have h1 : (fun p => L (c + projL S l p)) = (fun z => L (c + z)) ∘ projL S l := rfl
  have hc : ContDiff ℝ i (fun z => L (c + z)) := hL.comp (contDiff_const.add contDiff_id)
  rw [h1, (projL S l).iteratedFDeriv_comp_right hc x le_rfl, iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ _ : Fin i, ‖projL (N := N) S l‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg (projL (N := N) S l)) fun _ _ => norm_projL_le S l
  calc ‖iteratedFDeriv ℝ i L (c + projL S l x)‖ * ∏ _ : Fin i, ‖projL (N := N) S l‖
      ≤ ‖iteratedFDeriv ℝ i L (c + projL S l x)‖ * 1 := by gcongr
    _ = _ := mul_one _

/-- The injection of one link. -/
def injL (S : Finset (Link ℤ)) (l : S) : Lie N →L[ℝ] (S → Lie N) :=
  LinearMap.toContinuousLinearMap (LinearMap.single ℝ (fun _ : S => Lie N) l)

theorem injL_apply (S : Finset (Link ℤ)) (l : S) (v : Lie N) : injL S l v = Pi.single l v := rfl

theorem norm_injL_le (S : Finset (Link ℤ)) (l : S) : ‖injL (N := N) S l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [injL_apply, Pi.norm_single, one_mul]

theorem sum_injL (S : Finset (Link ℤ)) (g : S → Lie N) : ∑ l : S, injL S l (g l) = g := by
  simp only [injL_apply]
  exact Finset.univ_sum_single g

/-- **Jets at small base points.** -/
theorem jet_bound (k : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ), DependsOn f (S : Set (Link ℤ)) →
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S → ∀ (U₀ : Field ℤ (SU N)) (a₀ : S → Lie N), ‖a₀‖ < δ →
        ContDiffAt ℝ k (Gc f S U₀) (0, a₀) ∧
        ‖iteratedFDeriv ℝ k (Gc f S U₀) (0, a₀)‖ ≤
          C * (1 + (S.card : ℝ)) ^ k *
            ∑ i ∈ Finset.range (k + 1), ‖derivX f S (expMul (extendZero S a₀) U₀) i‖ := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) k
  set M3 : Lie N × Lie N × Lie N → Lie N := fun p => L (m3 N p) with hM3d
  have hM3 : ContDiff ℝ k M3 := hLc.comp contDiff_m3
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_M3 hL)
  have hK : ∀ i, ∃ Mi : ℝ, i ≤ k → ∀ p ∈ Metric.closedBall (0 : Lie N × Lie N × Lie N) (δ₁ / 2),
      ‖iteratedFDeriv ℝ i M3 p‖ ≤ Mi := fun i => by
    by_cases hi : i ≤ k
    · obtain ⟨Mi, hMi⟩ := (isCompact_closedBall (0 : Lie N × Lie N × Lie N) (δ₁ / 2)).exists_bound_of_continuousOn
        (hM3.continuous_iteratedFDeriv (by exact_mod_cast hi)).continuousOn
      exact ⟨Mi, fun _ p hp => hMi p hp⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Mf hMf using hK
  set Mk : ℝ := ∑ i ∈ Finset.range (k + 1), |Mf i| with hMk
  have hMk0 : 0 ≤ Mk := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMfk : ∀ i ≤ k, Mf i ≤ Mk := fun i hi =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Mf i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  refine ⟨δ₁ / 2, k.factorial * (1 + Mk) ^ k, by positivity, by positivity, ?_⟩
  intro S f hd hf U₀ a₀ ha₀
  set U₁ := expMul (extendZero S a₀) U₀ with hU₁
  set cS : S → Lie N × Lie N × Lie N := fun l => (a₀ l, 0, 0) with hcS
  set μ : (S → Lie N) × (S → Lie N) → (S → Lie N) := fun p l => M3 (cS l + projL S l p) with hμd
  have hμc : ContDiff ℝ k μ := contDiff_pi.2 fun l => hM3.comp (contDiff_const.add (projL S l).contDiff)
  set x : (S → Lie N) × (S → Lie N) := (0, a₀) with hx
  have hcx : ∀ l, cS l + projL S l x = (a₀ l, 0, a₀ l) := fun l => by
    rw [projL_apply]; simp [hcS, hx]
  have hμx : μ x = 0 := funext fun l => by
    show L (m3 N (cS l + projL S l x)) = 0
    rw [hcx, m3_diag, hL.self_of_nhds, YMFlow.Lib.SUChart.lg_one]
  have hnorm : ∀ l : S, ‖a₀ l‖ < δ₁ / 2 := fun l => (norm_le_pi_norm a₀ l).trans_lt ha₀
  -- the good region
  set s₀ := Metric.ball (0 : (S → Lie N) × (S → Lie N)) (δ₁ / 2) with hs₀
  have hxs₀ : x ∈ s₀ := by
    rw [hs₀, Metric.mem_ball, dist_zero_right, hx, Prod.norm_def, norm_zero]
    exact max_lt (by positivity) ha₀
  have hid : ∀ p ∈ s₀, Gc f S U₀ p = chart f S U₁ (μ p) := by
    intro p hp
    rw [hs₀, Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp
    have hp1 := (le_max_left _ _).trans_lt hp
    have hp2 := (le_max_right _ _).trans_lt hp
    unfold Gc chart
    apply hd
    intro e he
    have heS : e ∈ S := he
    simp only [expMul, extendZero, dif_pos heS, hU₁]
    set l : S := ⟨e, heS⟩
    have hmem : (a₀ l, p.1 l, p.2 l) ∈ Metric.ball (0 : Lie N × Lie N × Lie N) δ₁ := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
      refine max_lt ((hnorm l).trans (by linarith)) (max_lt ?_ ?_)
      · exact (norm_le_pi_norm p.1 l).trans_lt (hp1.trans (by linarith))
      · exact (norm_le_pi_norm p.2 l).trans_lt (hp2.trans (by linarith))
    have h1 := hball _ hmem
    have h2 : μ p l = L (m3 N (a₀ l, p.1 l, p.2 l)) := by
      show L (m3 N (cS l + projL S l p)) = _
      rw [projL_apply]; simp [hcS]
    rw [h2, h1]
    simp only
    rw [mul_assoc (expSU (p.1 l) * expSU (p.2 l)), ← mul_assoc (expSU (-a₀ l)), YMFlow.Lib.SUChart.expSU_neg_mul, one_mul,
      mul_assoc]
  -- the chart is `C^k` on an open neighbourhood of `0`
  obtain ⟨u, hu, huc⟩ := ((hf U₁).of_le (by exact_mod_cast le_top : ((k : ℕ∞) : WithTop ℕ∞) ≤ _)).contDiffOn
    (m := k) le_rfl (by simp)
  obtain ⟨t, htu, hto, h0t⟩ := mem_nhds_iff.1 hu
  have hct : ContDiffOn ℝ k (chart f S U₁) t := huc.mono htu
  set s := s₀ ∩ μ ⁻¹' t with hs
  have hso : IsOpen s := Metric.isOpen_ball.inter (hto.preimage hμc.continuous)
  have hxs : x ∈ s := ⟨hxs₀, by show μ x ∈ t; rw [hμx]; exact h0t⟩
  have hmaps : MapsTo μ s t := fun p hp => hp.2
  have hcomp : ContDiffOn ℝ k (chart f S U₁ ∘ μ) s := hct.comp hμc.contDiffOn hmaps
  have hGe : Gc f S U₀ =ᶠ[𝓝 x] chart f S U₁ ∘ μ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxs₀] with p hp
    exact hid p hp
  refine ⟨(hcomp.contDiffAt (hso.mem_nhds hxs)).congr_of_eventuallyEq hGe, ?_⟩
  rw [(hGe.iteratedFDeriv ℝ k).self_of_nhds, ← iteratedFDerivWithin_of_isOpen k hso hxs]
  have hC : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i (chart f S U₁) t (μ x)‖ ≤
      ∑ i ∈ Finset.range (k + 1), ‖derivX f S U₁ i‖ := by
    intro i hi
    rw [hμx, iteratedFDerivWithin_of_isOpen i hto h0t]
    exact Finset.single_le_sum (f := fun i => ‖derivX f S U₁ i‖) (fun i _ => norm_nonneg (derivX f S U₁ i))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set D : ℝ := (1 + (S.card : ℝ)) * (1 + Mk) with hDd
  have hD1 : 1 ≤ D := by
    rw [hDd]; nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i μ s x‖ ≤ D ^ i := by
    intro i hi1 hik
    rw [iteratedFDerivWithin_of_isOpen i hso hxs]
    have hμsum : μ = fun p => ∑ l : S, injL S l (M3 (cS l + projL S l p)) := by
      funext p
      rw [sum_injL]
    have hcd : ∀ l : S, ContDiff ℝ i (fun p => injL S l (M3 (cS l + projL S l p))) := fun l =>
      ((injL S l).contDiff.comp (hM3.comp (contDiff_const.add (projL S l).contDiff))).of_le
        (by exact_mod_cast hik)
    rw [hμsum, iteratedFDeriv_sum fun l _ => hcd l, Finset.sum_apply]
    have hterm : ∀ l : S, ‖iteratedFDeriv ℝ i (fun p => injL S l (M3 (cS l + projL S l p))) x‖ ≤ Mk := by
      intro l
      have h1 := (injL S l).norm_iteratedFDeriv_comp_left (f := fun p => M3 (cS l + projL S l p)) (x := x)
        ((hM3.comp (contDiff_const.add (projL S l).contDiff)).contDiffAt) (n := i) (by exact_mod_cast hik)
      have h2 := norm_comp_affine_le (hM3.of_le (by exact_mod_cast hik)) S l (cS l) x
      have h3 : cS l + projL S l x ∈ Metric.closedBall (0 : Lie N × Lie N × Lie N) (δ₁ / 2) := by
        rw [hcx, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, norm_zero]
        exact max_le (hnorm l).le (max_le (by positivity) (hnorm l).le)
      have h4 := hMf i hik _ h3
      calc _ ≤ ‖injL (N := N) S l‖ * ‖iteratedFDeriv ℝ i (fun p => M3 (cS l + projL S l p)) x‖ := h1
        _ ≤ 1 * Mk := by
          gcongr
          · exact norm_injL_le S l
          · exact h2.trans (h4.trans (hMfk i hik))
        _ = Mk := one_mul _
    calc ‖∑ l : S, iteratedFDeriv ℝ i (fun p => injL S l (M3 (cS l + projL S l p))) x‖
        ≤ ∑ l : S, ‖iteratedFDeriv ℝ i (fun p => injL S l (M3 (cS l + projL S l p))) x‖ := norm_sum_le _ _
      _ ≤ ∑ _l : S, Mk := Finset.sum_le_sum fun l _ => hterm l
      _ = S.card * Mk := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ D := by
        rw [hDd]; nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  have hmain := norm_iteratedFDerivWithin_comp_le hct hμc.contDiffOn (le_refl (k : WithTop ℕ∞))
    hto.uniqueDiffOn hso.uniqueDiffOn hmaps hxs hC hD
  refine hmain.trans (le_of_eq ?_)
  rw [hDd, mul_pow]; ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology Matrix
open Filter
open YMFlow
variable {N : ℕ}

theorem eventually_expSU_logSU :
    ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), ∀ h : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
      expSU (logSU ⟨M, h⟩) = ⟨M, h⟩ := by
  filter_upwards [YMFlow.Lib.SUChart.eventually_expSU_lg, YMFlow.Lib.SUChart.eventually_logSeries_eq_lmat] with M h1 h2 h
  have : logSU (⟨M, h⟩ : SU N) = YMFlow.Lib.SUChart.lg N M := by
    show skewPart (logSeries M) = YMFlow.Lib.SUChart.skewL N (YMFlow.Lib.SUChart.lmat N M)
    rw [h2]; rfl
  rw [this, h1 h]

theorem norm_sub_one_eq (hN : 0 < N) (V : SU N) : ‖(V : YMFlow.Lib.SUChart.Mat N) - 1‖ = Real.sqrt N * absSU V := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 2 * YMFlow.rho V = ‖(V : YMFlow.Lib.SUChart.Mat N) - 1‖ ^ 2 / N := by
    rw [YMFlow.Lib.Misc.frob_sq_sub_one, YMFlow.rho]
    field_simp
  rw [absSU, h2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_div_cancel₀]
  exact (Real.sqrt_pos.2 hN').ne'

/-- **A radius for `exp ∘ log = id`**: `expSU (logSU V) = V` for `absSU V ≤ η`. -/
theorem expSU_logSU_of_absSU (hN : 0 < N) :
    ∃ η : ℝ, 0 < η ∧ ∀ V : SU N, absSU V ≤ η → expSU (logSU V) = V := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_expSU_logSU (N := N))
  have hs : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine ⟨δ / (2 * Real.sqrt N), by positivity, fun V hV => ?_⟩
  have hd : dist (V : YMFlow.Lib.SUChart.Mat N) 1 < δ := by
    rw [dist_eq_norm, norm_sub_one_eq hN]
    calc Real.sqrt N * absSU V ≤ Real.sqrt N * (δ / (2 * Real.sqrt N)) := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  exact h hd V.2

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hol_translate (U : Field ℤ (SU N)) (v : Pt ℤ) (p : Plaq ℤ) :
    hol (translate v U) p = hol U (p.1 + v, p.2) := by
  simp only [hol, translate, add_right_comm]

theorem hol_translate_magField (hN : 0 < N) (X : Lie N) (s δ : ℝ) (hδ : 0 ≤ δ)
    (hs : absSU (expSU (s • X)) ≤ δ) (v : Pt ℤ) (p : Plaq ℤ) :
    absSU (hol (translate v (magField X s)) p) ≤ δ := by
  rw [hol_translate, YMFlow.Lib.Misc.magField_eq]
  exact YMFlow.Lib.Misc.hol_magA_le hN X s 0 δ hδ hs _

theorem hol_translate_magTilde (hN : 0 < N) (b : ℕ) (X : Lie N) (t δ : ℝ) (hδ : 0 ≤ δ)
    (hs : absSU (expSU ((t / (b : ℝ) ^ 2) • X)) ≤ δ) (v : Pt ℤ) (p : Plaq ℤ) :
    absSU (hol (translate v (magTilde b X t)) p) ≤ δ := by
  rw [magTilde, YMFlow.Lib.Misc.translate_gaugeAct, YMFlow.Lib.Haar.absSU_hol_gauge]
  exact hol_translate_magField hN X _ δ hδ hs v p

theorem q_chart (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (A : Field ℤ (Lie N)) (s : ℝ) :
    chartSU (K.q i) (ballLinks (K.R₀ * K.b)) U (s • YMFlow.Lib.Misc.rT _ A) =
      fun a k => ((K.q i (expMul (s • A) U) : SU N) : Matrix (Fin N) (Fin N) ℂ) a k := by
  have : K.q i (expMul (extendZero (ballLinks (K.R₀ * K.b)) (s • YMFlow.Lib.Misc.rT _ A)) U) =
      K.q i (expMul (s • A) U) := by
    refine K.q_local i _ _ fun l hl => ?_
    have hl' : l ∈ ballLinks (K.R₀ * K.b) := (YMFlow.Lib.Misc.mem_ball_iff l i _).1 hl
    simp only [expMul, extendZero, dif_pos hl', Pi.smul_apply, YMFlow.Lib.Misc.rT]
  unfold chartSU
  rw [this]

/-- `ρ(V W⁻¹)` as a function of the entries of `W`. -/
def rhoF (V : SU N) (w : Fin N → Fin N → ℂ) : ℝ :=
  1 - (∑ a, ∑ k, (V : Matrix (Fin N) (Fin N) ℂ) a k * starRingEnd ℂ (w a k)).re / N

theorem rho_eq_rhoF (V W : SU N) :
    YMFlow.rho (V * W⁻¹) = rhoF V fun a k => (W : Matrix (Fin N) (Fin N) ℂ) a k := by
  unfold YMFlow.rho rhoF
  congr 3

theorem differentiable_rhoF (V : SU N) : Differentiable ℝ (rhoF V) := by
  unfold rhoF
  fun_prop

theorem rho_term_hasDerivAt (K : Construction N ε) (U : Field ℤ (SU N))
    (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) (i : Dir) (A : Field ℤ (Lie N)) (V : SU N) :
    ∃ d, HasDerivAt (fun s : ℝ => YMFlow.rho (V * (K.q i (expMul (s • A) U))⁻¹)) d 0 := by
  obtain ⟨δ₁, h1, h⟩ := K.q_smooth
  have hc := h i U fun p _ => (hU p).trans_lt h1
  have hd : DifferentiableAt ℝ (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) U)
      ((0 : ℝ) • YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) A) := by
    rw [zero_smul]; exact hc.differentiableAt (by simp)
  have hl : DifferentiableAt ℝ (fun s : ℝ => s • YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) A) 0 := by fun_prop
  have hcomp := (differentiable_rhoF V _).comp (0 : ℝ) (hd.comp (0 : ℝ) hl)
  refine ⟨_, hcomp.hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
  simp only [Function.comp_apply]
  rw [q_chart, rho_eq_rhoF]

/-- The coarse links whose `Q_f` can read the link `e` (a box around `e`). -/
def Fbox (e : Link ℤ) (R : ℕ) : Finset (Link ℤ) :=
  Fintype.piFinset (fun k => Finset.Icc (-(((e.1 k).natAbs + R : ℕ) : ℤ)) (((e.1 k).natAbs + R : ℕ) : ℤ)) ×ˢ
    (Finset.univ : Finset Dir)

theorem mem_Fbox (b : ℕ) (hb : 0 < b) (R : ℕ) (e : Link ℤ) (y : Pt ℤ) (i : Dir) (l : Pt ℤ)
    (hl : pdist l 0 ≤ R) (h : l + coarseZ b y = e.1) : ((y, i) : Link ℤ) ∈ Fbox e R := by
  simp only [Fbox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true]
  intro k
  have hk := congrFun h k
  simp only [coarseZ, Pi.add_apply] at hk
  have hlk := (YMFlow.Lib.LatticeSym.pdist_le_iff l 0 R).1 hl k
  simp only [Pi.zero_apply, sub_zero] at hlk
  have hy : (y k).natAbs ≤ ((b : ℤ) * y k).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (by simp; omega)
  constructor <;> omega

/-- The term of the coarse link `f` in `Φ(exp(sY1_e)U, V) - Φ(U, V)`. -/
def rhoT (K : Construction N ε) (V U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N) (f : Link ℤ) (s : ℝ) : ℝ :=
  YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1) (expMul (s • atLink e Y) U)))⁻¹) -
    YMFlow.rho (V f * (K.q f.2 (translate (coarseZ K.b f.1) U))⁻¹)

theorem rhoT_eq_zero (K : Construction N ε) (V U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N) (f : Link ℤ)
    (hf : f ∉ Fbox e (K.R₀ * K.b)) (s : ℝ) : rhoT K V U e Y f s = 0 := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have : K.q f.2 (translate (coarseZ K.b f.1) (expMul (s • atLink e Y) U)) =
      K.q f.2 (translate (coarseZ K.b f.1) U) := by
    refine K.q_local f.2 _ _ fun l hl => ?_
    have hne : ((l.1 + coarseZ K.b f.1, l.2) : Link ℤ) ≠ e := by
      intro h
      apply hf
      have hl' : pdist l.1 0 ≤ K.R₀ * K.b := hl
      have := mem_Fbox K.b hb (K.R₀ * K.b) e f.1 f.2 l.1 hl' (congrArg Prod.fst h)
      simpa using this
    simp only [translate, expMul, Pi.smul_apply, atLink, Pi.single_eq_of_ne hne, smul_zero, YMFlow.Lib.SUChart.expSU_zero',
      one_mul]
  rw [rhoT, this, sub_self]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type}

theorem curve_shift (F : (ι → SU N) → ℝ) (V : ι → SU N) (B : ι → Lie N) (t : ℝ) :
    (fun s : ℝ => F (HS.expMul (s • B) (HS.expMul (t • B) V))) =
      fun s : ℝ => F (HS.expMul ((s + t) • B) V) :=
  funext fun s => by rw [YMFlow.Lib.SUChart.expMul_add_smul]

theorem hasDerivAt_curve {F : (ι → SU N) → ℝ} {V : ι → SU N} {B : ι → Lie N}
    (h : ContDiff ℝ ∞ (fun t : ℝ => F (HS.expMul (t • B) V))) (t : ℝ) :
    HasDerivAt (fun t : ℝ => F (HS.expMul (t • B) V)) (HS.vDeriv F (HS.expMul (t • B) V) B) t := by
  have e : HS.vDeriv F (HS.expMul (t • B) V) B = deriv (fun t : ℝ => F (HS.expMul (t • B) V)) t := by
    unfold HS.vDeriv
    rw [curve_shift]
    have := deriv_comp_add_const (fun t : ℝ => F (HS.expMul (t • B) V)) t 0
    rwa [zero_add] at this
  rw [e]
  exact (h.differentiable (by simp) t).hasDerivAt

theorem hasDerivAt_curve2 {F : (ι → SU N) → ℝ} {V : ι → SU N} {B : ι → Lie N}
    (h : ContDiff ℝ ∞ (fun t : ℝ => F (HS.expMul (t • B) V))) (t : ℝ) :
    HasDerivAt (fun t : ℝ => HS.vDeriv F (HS.expMul (t • B) V) B)
      (HS.vHess F (HS.expMul (t • B) V) B) t := by
  have e0 : (fun t : ℝ => HS.vDeriv F (HS.expMul (t • B) V) B) =
      deriv (fun t : ℝ => F (HS.expMul (t • B) V)) :=
    funext fun t => (hasDerivAt_curve h t).deriv.symm
  have e : HS.vHess F (HS.expMul (t • B) V) B =
      deriv (deriv (fun t : ℝ => F (HS.expMul (t • B) V))) t := by
    unfold HS.vHess
    rw [curve_shift]
    have := congrFun (iteratedDeriv_comp_add_const 2 (fun t : ℝ => F (HS.expMul (t • B) V)) t) 0
    rw [this, zero_add, iteratedDeriv_succ, iteratedDeriv_one]
  rw [e0, e]
  have h1 : ContDiff ℝ ∞ (deriv (fun t : ℝ => F (HS.expMul (t • B) V))) :=
    (contDiff_infty_iff_deriv.1 h).2
  exact (h1.differentiable (by simp) t).hasDerivAt

/-- The second derivative from two successive first derivatives along the curve. -/
theorem vHess_of_hasDerivAt {F : (ι → SU N) → ℝ} {V : ι → SU N} {B : ι → Lie N} {f' : ℝ → ℝ}
    {f'' : ℝ} (h1 : ∀ t, HasDerivAt (fun t : ℝ => F (HS.expMul (t • B) V)) (f' t) t)
    (h2 : HasDerivAt f' f'' 0) : HS.vHess F V B = f'' := by
  unfold HS.vHess
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t : ℝ => F (HS.expMul (t • B) V)) = f'
    from funext fun t => (h1 t).deriv]
  exact h2.deriv

theorem vDeriv_exp_neg {H : (ι → SU N) → ℝ} {V : ι → SU N} {B : ι → Lie N}
    (h : ContDiff ℝ ∞ (fun t : ℝ => H (HS.expMul (t • B) V))) :
    HS.vDeriv (fun V => Real.exp (-H V)) V B = -HS.vDeriv H V B * Real.exp (-H V) := by
  have h1 := (hasDerivAt_curve h 0).neg.exp
  simp only [zero_smul, YMFlow.Lib.SUChart.expMul_zero, Pi.neg_apply] at h1
  unfold HS.vDeriv at h1 ⊢
  rw [mul_comm]
  exact h1.deriv

theorem vHess_exp_neg {H : (ι → SU N) → ℝ} {V : ι → SU N} {B : ι → Lie N}
    (h : ContDiff ℝ ∞ (fun t : ℝ => H (HS.expMul (t • B) V))) :
    HS.vHess (fun V => Real.exp (-H V)) V B =
      (HS.vDeriv H V B ^ 2 - HS.vHess H V B) * Real.exp (-H V) := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-H (HS.expMul (t • B) V)))
      (Real.exp (-H (HS.expMul (t • B) V)) * -HS.vDeriv H (HS.expMul (t • B) V) B) t :=
    fun t => (hasDerivAt_curve h t).neg.exp
  refine vHess_of_hasDerivAt (F := fun V => Real.exp (-H V)) h1 ?_
  have h2 := (h1 0).mul (hasDerivAt_curve2 h 0).neg
  simp only [zero_smul, YMFlow.Lib.SUChart.expMul_zero, Pi.neg_apply] at h2
  refine h2.congr_deriv ?_
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type}
variable [Fintype ι]

theorem contDiff_curve {F : (ι → SU N) → ℝ} {V : ι → SU N}
    (h : ContDiff ℝ ∞ (fun a : ι → Lie N => F (HS.expMul a V))) (B : ι → Lie N) :
    ContDiff ℝ ∞ (fun t : ℝ => F (HS.expMul (t • B) V)) :=
  h.comp (g := fun a : ι → Lie N => F (HS.expMul a V)) (f := fun t : ℝ => t • B)
    (contDiff_id.smul contDiff_const)

theorem iteratedDeriv_curve {F : (ι → SU N) → ℝ} {V : ι → SU N}
    (h : ContDiff ℝ ∞ (fun a : ι → Lie N => F (HS.expMul a V))) (B : ι → Lie N) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => F (HS.expMul (t • B) V)) 0 =
      iteratedFDeriv ℝ k (fun a : ι → Lie N => F (HS.expMul a V)) 0 (fun _ => B) := by
  have key := ((ContinuousLinearMap.id ℝ ℝ).smulRight B).iteratedFDeriv_comp_right h (0 : ℝ)
    (i := k) (by exact_mod_cast le_top)
  have e1 : (fun a : ι → Lie N => F (HS.expMul a V)) ∘ ((ContinuousLinearMap.id ℝ ℝ).smulRight B) =
      fun t : ℝ => F (HS.expMul (t • B) V) := by
    funext t
    simp
  rw [e1] at key
  rw [iteratedDeriv_eq_iteratedFDeriv, key]
  simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.RegFam

open scoped Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type}
variable [Fintype ι]

/-- The bounds of `Flow.TransRegular` for a regular family. -/
theorem deriv_bounds {X : Type} {p : X → (ι → SU N) → ℝ} (h : RegFam p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x V (B : ι → Lie N),
      |HS.vDeriv (p x) V B| ≤ C * Real.sqrt (HS.vNormSq B) ∧
        |HS.vHess (p x) V B| ≤ C * HS.vNormSq B := by
  obtain ⟨C1, h1⟩ := h.bound 1
  obtain ⟨C2, h2⟩ := h.bound 2
  refine ⟨|C1| + |C2|, by positivity, fun x V B => ?_⟩
  have hn := YMFlow.Lib.Misc.norm_sq_le_vNormSq B
  have hs : ‖B‖ ≤ Real.sqrt (HS.vNormSq B) := Real.le_sqrt_of_sq_le hn
  constructor
  · unfold HS.vDeriv
    rw [← iteratedDeriv_one, iteratedDeriv_curve (h.smooth x V) B 1, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Finset.univ_unique, Finset.prod_singleton]
    refine mul_le_mul ((h1 x V).trans ?_) hs (norm_nonneg _) (by positivity)
    linarith [le_abs_self C1, abs_nonneg C2]
  · unfold HS.vHess
    rw [iteratedDeriv_curve (h.smooth x V) B 2, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul ((h2 x V).trans ?_) hn (by positivity) (by positivity)
    linarith [le_abs_self C2, abs_nonneg C1]

end YMFlow.Lib.Taylor.RegFam

namespace YMFlow.Lib.Taylor

open scoped Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type}
variable [Fintype ι]

theorem measurable_of_hasDerivAt {X : Type} [MeasurableSpace X] {q : X → ℝ → ℝ} {q' : X → ℝ}
    (hm : ∀ t, Measurable fun x => q x t) (hd : ∀ x, HasDerivAt (q x) (q' x) 0) : Measurable q' := by
  have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0)⟩
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) x => (1 / ((n : ℝ) + 1))⁻¹ • (q x (0 + 1 / ((n : ℝ) + 1)) - q x 0))
    (fun n => by simp only [smul_eq_mul]; exact ((hm _).sub (hm _)).const_mul _) (tendsto_pi_nhds.2 fun x => ?_)
  exact (hd x).tendsto_slope_zero.comp hu

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.RegFam

open scoped Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type}
variable [Fintype ι]

theorem measurable_vDeriv {X : Type} [MeasurableSpace X] {p : X → (ι → SU N) → ℝ}
    (h : RegFam p) (hm : ∀ V, Measurable fun x => p x V) (V : ι → SU N) (B : ι → Lie N) :
    Measurable fun x => HS.vDeriv (p x) V B := by
  refine measurable_of_hasDerivAt (q := fun x t => p x (HS.expMul (t • B) V)) (fun t => hm _)
    fun x => ?_
  have := hasDerivAt_curve (contDiff_curve (h.smooth x V) B) 0
  rwa [zero_smul, YMFlow.Lib.SUChart.expMul_zero] at this

theorem measurable_vHess {X : Type} [MeasurableSpace X] {p : X → (ι → SU N) → ℝ}
    (h : RegFam p) (hm : ∀ V, Measurable fun x => p x V) (V : ι → SU N) (B : ι → Lie N) :
    Measurable fun x => HS.vHess (p x) V B := by
  refine measurable_of_hasDerivAt (q := fun x t => HS.vDeriv (p x) (HS.expMul (t • B) V) B)
    (fun t => h.measurable_vDeriv hm _ B) fun x => ?_
  have := hasDerivAt_curve2 (contDiff_curve (h.smooth x V) B) 0
  rwa [zero_smul, YMFlow.Lib.SUChart.expMul_zero] at this

end YMFlow.Lib.Taylor.RegFam

namespace YMFlow.Lib.Taylor

open scoped Topology ContDiff
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type}
variable [Fintype ι]

theorem hasDerivAt_integral_mul {X : Type} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
    (hG : Integrable G ν) {q q' : X → ℝ → ℝ} (hm : ∀ t, Measurable fun x => q x t)
    (hm' : ∀ t, Measurable fun x => q' x t) (hd : ∀ x t, HasDerivAt (q x) (q' x t) t) {A C : ℝ}
    (hA : ∀ x t, |q x t| ≤ A) (hC : ∀ x t, |q' x t| ≤ C) (t : ℝ) :
    HasDerivAt (fun t => ∫ x, G x * q x t ∂ν) (∫ x, G x * q' x t ∂ν) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t)
    (F := fun t x => G x * q x t) (F' := fun t x => G x * q' x t) (bound := fun x => ‖G x‖ * C)
    Filter.univ_mem
    (Eventually.of_forall fun s => hG.aestronglyMeasurable.mul (hm s).aestronglyMeasurable)
    (hG.mul_bdd (hm t).aestronglyMeasurable (Eventually.of_forall fun x => hA x t))
    (hG.aestronglyMeasurable.mul (hm' t).aestronglyMeasurable)
    (Eventually.of_forall fun x s _ => ?_) (hG.norm.mul_const C)
    (Eventually.of_forall fun x s _ => (hd x s).const_mul (G x))).2
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x s) (norm_nonneg _)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The function `y ↦ f(exp(extendZero_X y))` of the coordinates on the links of `X`. -/
def gX (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (y : X → Lie N) : ℝ :=
  f (expField (extendZero X y))

theorem contDiff_gX {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} (hf : IsCk 3 f X) :
    ContDiff ℝ 3 (gX f X) := by
  refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
  set U₀ := expField (extendZero X y₀)
  set C : X → YMFlow.Lib.SUChart.Mat N := fun e => star (NormedSpace.exp (y₀ e).mat)
  set Ψ : (X → Lie N) → (X → Lie N) := fun y e => YMFlow.Lib.SUChart.lg N (NormedSpace.exp (YMFlow.Lib.SUChart.iota N (y e)) * C e)
  have hU1 : ∀ e : X, NormedSpace.exp (y₀ e).mat * C e = 1 := fun e =>
    Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.1 (expSU (y₀ e)).2).1
  have hlin : ∀ e : X, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : X → Lie N => NormedSpace.exp (YMFlow.Lib.SUChart.iota N (y e)) * C e) := fun e =>
    (YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_apply ℝ (Lie N) e))).mul contDiff_const
  have hΨ0 : Ψ y₀ = 0 := funext fun e => by
    simp only [Ψ, YMFlow.Lib.SUChart.iota_apply, hU1, YMFlow.Lib.SUChart.lg_one, Pi.zero_apply]
  have hΨ : ContDiffAt ℝ 3 Ψ y₀ := by
    refine contDiffAt_pi.2 fun e => ?_
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.lg N) (NormedSpace.exp (YMFlow.Lib.SUChart.iota N (y₀ e)) * C e) := by
      rw [YMFlow.Lib.SUChart.iota_apply, hU1 e]; exact YMFlow.Lib.SUChart.contDiffAt_lg
    exact (h1.comp y₀ (hlin e).contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
  have hch : ContDiffAt ℝ 3 (chart f X U₀) (Ψ y₀) := by rw [hΨ0]; exact hf U₀
  refine (hch.comp y₀ hΨ).congr_of_eventuallyEq ?_
  have hev : ∀ e : X, ∀ᶠ y in 𝓝 y₀, ∀ h : NormedSpace.exp (YMFlow.Lib.SUChart.iota N (y e)) * C e ∈
      Matrix.specialUnitaryGroup (Fin N) ℂ,
      expSU (YMFlow.Lib.SUChart.lg N (NormedSpace.exp (YMFlow.Lib.SUChart.iota N (y e)) * C e)) = ⟨_, h⟩ := by
    intro e
    have ht : Tendsto (fun y : X → Lie N => NormedSpace.exp (YMFlow.Lib.SUChart.iota N (y e)) * C e) (𝓝 y₀) (𝓝 1) := by
      have := (hlin e).continuous.tendsto y₀
      rwa [YMFlow.Lib.SUChart.iota_apply, hU1 e] at this
    exact ht.eventually YMFlow.Lib.SUChart.eventually_expSU_lg
  filter_upwards [Filter.eventually_all.2 hev] with y hy
  show f (expField (extendZero X y)) = f (expMul (extendZero X (Ψ y)) U₀)
  congr 1
  funext l
  simp only [expMul, expField, extendZero, U₀]
  split_ifs with hl
  · have hmem : NormedSpace.exp (YMFlow.Lib.SUChart.iota N (y ⟨l, hl⟩)) * C ⟨l, hl⟩ ∈
        Matrix.specialUnitaryGroup (Fin N) ℂ := (expSU (y ⟨l, hl⟩) * (expSU (y₀ ⟨l, hl⟩))⁻¹).2
    show _ = expSU (YMFlow.Lib.SUChart.lg N (NormedSpace.exp (YMFlow.Lib.SUChart.iota N (y ⟨l, hl⟩)) * C ⟨l, hl⟩)) * _
    rw [hy ⟨l, hl⟩ hmem]
    apply Subtype.ext
    show NormedSpace.exp (y ⟨l, hl⟩).mat = NormedSpace.exp (YMFlow.Lib.SUChart.iota N (y ⟨l, hl⟩)) * C ⟨l, hl⟩ *
      NormedSpace.exp (y₀ ⟨l, hl⟩).mat
    have hu : star (NormedSpace.exp (y₀ ⟨l, hl⟩).mat) * NormedSpace.exp (y₀ ⟨l, hl⟩).mat = 1 :=
      Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.1 (expSU (y₀ ⟨l, hl⟩)).2).1
    rw [mul_assoc, YMFlow.Lib.SUChart.iota_apply]
    simp only [C]
    rw [hu, mul_one]
  · rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]

/-- `π_t A = (β^{-1/2} A_{l + x})_{l ∈ X}` for `t = (x, X)`. -/
def projF (β : ℝ) (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) : t.2 → Lie N :=
  fun l => β ^ (-(1 : ℝ) / 2) • A (l.1.1 + t.1, l.1.2)

theorem projF_slice {j : ℕ} (β : ℝ) (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (V : Fin j → Field ℤ (Lie N)) (s : Fin j → ℝ) :
    projF β t (A + ∑ i, s i • V i) = projF β t A + ∑ i, s i • projF β t (V i) := by
  funext l
  simp only [projF, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {β : ℝ} (R : WeaklyLocal N β)

theorem term_eq_gX (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) :
    R.term t A = gX (R.a t.2) t.2 (projF β t A) := by
  unfold WeaklyLocal.term wlTerm gX
  apply R.dep t.2
  intro l hl
  have hl' : l ∈ t.2 := hl
  simp [translate, expField, extendZero, hl', projF]

/-- The linear map `s ↦ Σ_i s_i w_i`. -/
def sliceL {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : Fin j → E) :
    (Fin j → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (w i)

theorem sliceL_apply {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : Fin j → E)
    (s : Fin j → ℝ) : sliceL w s = ∑ i, s i • w i := by
  simp [sliceL]

theorem sliceL_single {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : Fin j → E)
    (i : Fin j) : sliceL w (Pi.single i 1) = w i := by
  rw [sliceL_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- The coordinate derivatives of a term are the iterated derivatives of `gX` at `π_t A`. -/
theorem dirDeriv_term_eq {j : ℕ} (hj : j ≤ 3) (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    dirDeriv (R.term t) A es Xs = iteratedFDeriv ℝ j (gX (R.a t.2) t.2) (projF β t A)
      (fun i => projF β t (atLink (es i) (Xs i))) := by
  unfold dirDeriv
  set w : Fin j → (t.2 → Lie N) := fun i => projF β t (atLink (es i) (Xs i))
  have hfun : (fun s : Fin j → ℝ => R.term t (A + ∑ i, s i • atLink (es i) (Xs i))) =
      (fun y => gX (R.a t.2) t.2 (projF β t A + y)) ∘ sliceL w := by
    funext s
    simp only [Function.comp, term_eq_gX, projF_slice, sliceL_apply, w]
  have hg : ContDiff ℝ 3 (fun y => gX (R.a t.2) t.2 (projF β t A + y)) :=
    (contDiff_gX (R.smooth t.2)).comp (contDiff_const.add contDiff_id)
  rw [hfun, (sliceL w).iteratedFDeriv_comp_right hg 0 (by exact_mod_cast hj),
    iteratedFDeriv_comp_add_left, map_zero, add_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [sliceL_single, w]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem abs_coord_le (A : Field ℤ (Lie N)) (x : Slot N) : |coord A x| ≤ ‖A x.1‖ := by
  unfold coord
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1 x.2, one_mul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem hol_one' (p : Plaq ℤ) : hol (1 : Field ℤ (SU N)) p = 1 := by
  simp [hol]

theorem contDiffAt_qchart (K : Construction N ε) (i : Dir) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartSU (K.q i) (XB K) 1) 0 := by
  obtain ⟨δ₁, hδ, hqs⟩ := K.q_smooth
  apply hqs i 1
  intro p _
  rw [hol_one', YMFlow.Lib.SUChart.absSU_one (by have := K.two_le_N; omega)]
  linarith [K.δ₀_pos]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set Metric Filter Topology
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {α : Type*}

/-- A function `C^n` at `0` is `C^n` with bounded derivatives on a ball. -/
theorem local_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → ℝ} (n : ℕ)
    (hg : ContDiffAt ℝ n g 0) : ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ v : V, ‖v‖ < r →
      ContDiffAt ℝ n g v ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k g v‖ ≤ M := by
  obtain ⟨u, hu, huo, hu0⟩ := _root_.eventually_nhds_iff.1 (hg.eventually (by simp))
  have hon : ContDiffOn ℝ n g u := fun y hy => (hu y hy).contDiffWithinAt
  have hcont : ∀ k ∈ Finset.range (n + 1), ∀ᶠ y in 𝓝 (0 : V),
      ‖iteratedFDeriv ℝ k g y‖ < ‖iteratedFDeriv ℝ k g 0‖ + 1 := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : ContinuousOn (iteratedFDeriv ℝ k g) u :=
      (hon.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk') huo.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen k huo).symm
    have hca : ContinuousAt (fun y => ‖iteratedFDeriv ℝ k g y‖) 0 :=
      (hc.continuousAt (huo.mem_nhds hu0)).norm
    exact hca.eventually_lt continuousAt_const (lt_add_one _)
  have hall := (eventually_all_finset _).2 hcont
  have hev := hall.and (huo.mem_nhds hu0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, ∑ k ∈ Finset.range (n + 1), (‖iteratedFDeriv ℝ k g 0‖ + 1),
    Finset.sum_nonneg fun _ _ => by positivity, fun v hv => ?_⟩
  have hv' : dist v 0 < r := by simpa using hv
  obtain ⟨hb, hvu⟩ := hball hv'
  refine ⟨hu v hvu, fun k hk => ?_⟩
  have hkm : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  refine (hb k hkm).le.trans ?_
  exact Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k g 0‖ + 1)
    (fun _ _ => by positivity) hkm

/-- The local bounds of a family. -/
def LocBound {V : α → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (g : ∀ i, V i → ℝ) (r : ℝ) (n : ℕ) (M : α → ℝ) : Prop :=
  ∀ i (v : V i), ‖v‖ < r → ContDiffAt ℝ n (g i) v ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k (g i) v‖ ≤ M i

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set Metric Filter Topology
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {α : Type*}
variable {V : α → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {g : ∀ i, V i → ℝ} {π : ∀ i, E →L[ℝ] V i} {r : ℝ} {n : ℕ} {M : α → ℝ}

theorem fam_comp (hπ : ∀ i, ‖π i‖ ≤ 1) (hg : LocBound g r n M) (hM : Summable M) :
    Fam (fun i => g i ∘ π i) r n M where
  smooth i y hy := by
    have hπy : ‖π i y‖ < r := lt_of_le_of_lt ((π i).le_of_opNorm_le (hπ i) y |>.trans
      (by rw [one_mul])) hy
    exact (hg i (π i y) hπy).1.comp y (π i).contDiff.contDiffAt
  bound i y hy k hk := by
    have hπy : ‖π i y‖ < r := lt_of_le_of_lt ((π i).le_of_opNorm_le (hπ i) y |>.trans
      (by rw [one_mul])) hy
    have h := hg i (π i y) hπy
    rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (π i) h.1 hk]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ∏ _j : Fin k, ‖π i‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hπ i
    have h2 := h.2 k hk
    calc ‖iteratedFDeriv ℝ k (g i) (π i y)‖ * ∏ _j : Fin k, ‖π i‖ ≤ M i * 1 :=
          mul_le_mul h2 h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            ((norm_nonneg _).trans h2)
      _ = M i := mul_one _
  summ := hM

theorem slot_comp (hπ : ∀ i, ‖π i‖ ≤ 1) (hg : LocBound g r n M) {lam : α → ℝ} (ι : G →L[ℝ] E)
    (hlam : ∀ i Z, ‖π i (ι Z)‖ ≤ lam i * ‖Z‖) :
    SlotBound (fun i => g i ∘ π i) r n M lam ι := by
  intro i y hy k hk u Z
  have hπy : ‖π i y‖ < r := lt_of_le_of_lt ((π i).le_of_opNorm_le (hπ i) y |>.trans
    (by rw [one_mul])) hy
  have h := hg i (π i y) hπy
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (π i) h.1 hk,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ((iteratedFDeriv ℝ (k + 1) (g i) (π i y)).le_opNorm _).trans ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h2 := h.2 (k + 1) hk
  have hM0 : 0 ≤ M i := (norm_nonneg _).trans h2
  have h3 : ∏ j : Fin k, ‖π i (u j)‖ ≤ ∏ j : Fin k, ‖u j‖ :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ =>
      ((π i).le_of_opNorm_le (hπ i) (u j)).trans (by rw [one_mul])
  have h4 : (∏ j : Fin k, ‖π i (u j)‖) * ‖π i (ι Z)‖ ≤ (∏ j : Fin k, ‖u j‖) * (lam i * ‖Z‖) :=
    mul_le_mul h3 (hlam i Z) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc ‖iteratedFDeriv ℝ (k + 1) (g i) (π i y)‖ * ((∏ j : Fin k, ‖π i (u j)‖) * ‖π i (ι Z)‖)
      ≤ M i * ((∏ j : Fin k, ‖u j‖) * (lam i * ‖Z‖)) :=
        mul_le_mul h2 h4 (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
          hM0
    _ = M i * lam i * (∏ j, ‖u j‖) * ‖Z‖ := by ring

/-- **A family read through linear maps is good**, with `Λ = Σ M_i λ_i`. -/
theorem good_comp (hπ : ∀ i, ‖π i‖ ≤ 1) (hg : LocBound g r n M) (hM : Summable M) {lam : α → ℝ}
    (ι : G →L[ℝ] E) (hlam : ∀ i Z, ‖π i (ι Z)‖ ≤ lam i * ‖Z‖)
    (hML : Summable fun i => M i * lam i) :
    Good (fun y => ∑' i, g i (π i y)) r n ι (∑' i, M i * lam i) :=
  (fam_comp hπ hg hM).good (slot_comp hπ hg ι hlam) hML

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of the Taylor coefficient of order `m`. -/
def Ltc (F : E → ℝ) (P : E) (ι : G →L[ℝ] E) : ℕ → (G →L[ℝ] ℝ)
  | 0 => 0
  | k + 1 => (k ! : ℝ)⁻¹ • slotL F k P ι

theorem hasFDerivAt_scaled {F : E → ℝ} {P : E} {s : ℝ} (hF : DifferentiableAt ℝ F (s • P))
    (ι : G →L[ℝ] E) :
    HasFDerivAt (fun X => F (s • (P + ι X))) (s • (fderiv ℝ F (s • P)).comp ι) 0 := by
  have hin : HasFDerivAt (fun X : G => s • (P + ι X)) (s • ι) 0 := by
    have h1 : HasFDerivAt (fun X : G => P + ι X) ι 0 := (ι.hasFDerivAt).const_add P
    exact h1.const_smul s
  have hF' : HasFDerivAt F (fderiv ℝ F (s • P)) (s • (P + ι 0)) := by
    rw [map_zero, add_zero]; exact hF.hasFDerivAt
  have := hF'.comp (0 : G) hin
  refine this.congr_fderiv ?_
  ext X
  simp

theorem hasFDerivAt_tc {F : E → ℝ} (m : ℕ) (hF : ContDiffAt ℝ m F 0) (P : E) (ι : G →L[ℝ] E) :
    HasFDerivAt (fun X => taylorCoeff m (fun σ => F (σ • (P + ι X)))) (Ltc F P ι m) 0 := by
  cases m with
  | zero =>
    have e : (fun X => taylorCoeff 0 (fun σ => F (σ • (P + ι X)))) = fun _ => F 0 := by
      funext X
      simp [taylorCoeff]
    rw [e]
    exact hasFDerivAt_const _ _
  | succ k => exact hasFDerivAt_taylorCoeff hF P ι

theorem Ltc_succ_apply (F : E → ℝ) (P : E) (ι : G →L[ℝ] E) (k : ℕ) (Z : G) :
    Ltc F P ι (k + 1) Z = (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ (k + 1) F 0 (Fin.snoc (fun _ => P) (ι Z)) := by
  simp only [Ltc, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, slotL_apply]

/-- Reindexing the coefficients of the pieces with `s^p`. -/
theorem sum_shift (Lt : ℕ → ℝ) (g : ℕ → ℝ) (h0 : Lt 0 = 0) (hS : ∀ k, Lt (k + 1) = g k) (p : ℕ)
    (s : ℝ) : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), s ^ j * (if p ≤ j then Lt (j - p) else 0) =
      ∑ k ∈ Finset.range (n - p), s ^ (p + 1 + k) * g k
  | 0 => by
    by_cases hp : p = 0
    · subst hp; simp [h0]
    · simp [hp]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_shift Lt g h0 hS p s n]
    by_cases hpn : p ≤ n
    · have e1 : n + 1 - p = (n - p) + 1 := by omega
      rw [e1, Finset.sum_range_succ, if_pos (by omega), hS]
      have e2 : p + 1 + (n - p) = n + 1 := by omega
      rw [e2]
    · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ p)]
      by_cases hp' : p = n + 1
      · subst hp'; simp [h0]
      · rw [if_neg (by omega), Nat.sub_eq_zero_of_le (by omega : n + 1 ≤ p)]
        simp

end YMFlow.Lib.Taylor
