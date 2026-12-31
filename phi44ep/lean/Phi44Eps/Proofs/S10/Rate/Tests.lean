module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local test bounds for Proposition 10.2

The partition argument of paper line 3508, using the form norm bound
of line 3104. The partition depends only on the radius of the tests.
-/

public noncomputable section

open Filter MeasureTheory Set Finset
open scoped BigOperators Manifold ContDiff ENNReal Topology

namespace Phi44Eps.Proofs.FixedRate

private abbrev DerivIndex := (k : Fin 3) × (Fin k → Fin 3)

private def derivAmplitude (h : Space → ℝ) (a : Space) (p : DerivIndex) : ℝ :=
  ⨆ z : Space, |coordDeriv p.2 h z| / (1 + ‖z - a‖)

private theorem derivAmplitude_bdd {h : Space → ℝ} (hh : IsC2Source h)
    (a : Space) (p : DerivIndex) :
    BddAbove (range fun z : Space => |coordDeriv p.2 h z| / (1 + ‖z - a‖)) := by
  obtain ⟨_, M, hM⟩ := hh
  have hM0 : 0 ≤ M := by
    simpa only [norm_zero, add_zero, mul_one] using (abs_nonneg _).trans (hM 0 (by decide) Fin.elim0 0)
  refine ⟨M * (1 + ‖a‖), ?_⟩
  rintro _ ⟨z, rfl⟩
  apply (div_le_iff₀ (by positivity)).2
  have hz : ‖z‖ ≤ ‖a‖ + ‖z - a‖ := by
    simpa only [add_sub_cancel, add_comm a z] using norm_add_le a (z - a)
  have hprod := mul_nonneg (norm_nonneg a) (norm_nonneg (z - a))
  have hweight : 1 + ‖z‖ ≤ (1 + ‖a‖) * (1 + ‖z - a‖) := by
    linarith only [hz, hprod]
  rw [mul_assoc]
  exact (hM p.1 (by omega) p.2 z).trans (mul_le_mul_of_nonneg_left hweight hM0)

private theorem c2Amplitude_nonneg (h : Space → ℝ) (a : Space) :
    0 ≤ c2Amplitude h a :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity

private theorem c2Amplitude_shift {h : Space → ℝ} (hh : IsC2Source h) (a b : Space) :
    1 + c2Amplitude h a ≤ (1 + ‖a - b‖) * (1 + c2Amplitude h b) := by
  have hshift (p : DerivIndex) :
      1 + derivAmplitude h a p ≤ (1 + ‖a - b‖) * (1 + derivAmplitude h b p) := by
    have H (z : Space) : ‖z - b‖ ≤ ‖a - b‖ + ‖z - a‖ := by
      simpa only [add_comm ‖a - b‖] using norm_sub_le_norm_sub_add_norm_sub z a b
    simpa only [derivAmplitude, amplitudeFrom, Real.one_rpow, one_mul, div_one] using
      (one_add_amplitudeFrom_le (ε := 0) (R := 1) (h := coordDeriv p.2 h)
        (ρ := fun z => ‖z - a‖) (ρ' := fun z => ‖z - b‖) one_pos (norm_nonneg (a - b))
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) H
        (by simpa only [Real.one_rpow, one_mul, div_one] using derivAmplitude_bdd hh b p))
  apply (le_sub_iff_add_le').1
  refine ciSup_le fun p => (le_sub_iff_add_le').2 ?_
  exact (hshift p).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_ciSup (Set.finite_range (derivAmplitude h b)).bddAbove p)) (by positivity))

private theorem unitTest_compact {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) :
    HasCompactSupport q :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a 1) fun z hz => by
    by_contra h
    exact hz (hq.eq_zero z (lt_of_not_ge (fun hle => h (by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hle))))

private theorem unitTest_deriv_opNorm {r : ℝ} {a z : Space} {q : Space → ℝ} (hq : IsLocalTest r a q)
    {k : ℕ} (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k q z‖ ≤ 9 := by
  let L := iteratedFDeriv ℝ k q z
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change ‖L‖ ≤ 9
  refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun v => ?_
  have hrepr (i : Fin k) : (∑ j, ((v i) j) • e j) = v i := by
    simpa only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using
      e.sum_repr (v i)
  have heval (j : Fin k → Fin 3) : ‖L (fun i => e (j i))‖ ≤ 1 := by
    simpa only [L, e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Real.norm_eq_abs, coordDeriv] using hq.bound k hk j z
  have hv : L v = ∑ j : Fin k → Fin 3, (∏ i, (v i) (j i)) * L (fun i => e (j i)) := by
    calc
      L v = L.toMultilinearMap (fun i => ∑ j, (v i) j • e j) := by simp only [hrepr]; rfl
      _ = _ := by
        rw [L.toMultilinearMap.map_sum]
        simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl
  calc
    ‖L v‖ ≤ ∑ j : Fin k → Fin 3, ‖(∏ i, (v i) (j i)) * L (fun i => e (j i))‖ := by
      rw [hv]
      exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin k → Fin 3, ∏ i, ‖v i‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_prod]
      exact mul_le_of_le_one_right (by positivity) (heval j) |>.trans
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => PiLp.norm_apply_le (v i) (j i))
    _ = (3 : ℝ) ^ k * ∏ i, ‖v i‖ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi_const,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 9 * ∏ i, ‖v i‖ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)) (by positivity)

/-- Fix a smooth partition on the closed unit ball. Translating this one partition gives
a decomposition with the same number of pieces and derivative bound at every centre. -/
private theorem split_local_tests (r : ℝ) (hr : 1 ≤ r) :
    ∃ (n : ℕ) (M : ℝ) (c : Fin n → Space), 0 < n ∧ 0 < M ∧ (∀ j, ‖c j‖ ≤ r) ∧
      ∀ (a : Space) (q : Space → ℝ), IsLocalTest r a q →
        ∃ u : Fin n → Space → ℝ, q = (∑ j, M • u j) ∧
          ∀ j b, dist b (a + c j) < 1 / 2 → IsUnitTest b (u j) := by
  classical
  let K := Metric.closedBall (0 : Space) r
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Space) r).elim_finite_subcover
    (fun c : K => Metric.ball (c : Space) (1 / 2)) (fun _ => Metric.isOpen_ball) (by
      intro z hz
      exact mem_iUnion_of_mem ⟨z, hz⟩ (Metric.mem_ball_self (by norm_num)))
  have hs0 : s.Nonempty := by
    obtain ⟨j, hj, _⟩ := mem_iUnion₂.1 (hs (Metric.mem_closedBall_self (zero_le_one.trans hr)))
    exact ⟨j, hj⟩
  let n := s.card
  let toCentre (j : Fin n) : K := (s.equivFin.symm j).val
  let c (j : Fin n) : Space := toCentre j
  let U (j : Fin n) := Metric.ball (c j) (1 / 2)
  have hcover : K ⊆ ⋃ j, U j := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (hs hz)
    exact mem_iUnion_of_mem (s.equivFin ⟨j, hj⟩) (by simpa only [U, c, toCentre, Equiv.symm_apply_apply])
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Space)) (Metric.isClosed_closedBall : IsClosed K) U (fun _ => Metric.isOpen_ball) hcover
  have hψsmooth (j : Fin n) : ContDiff ℝ ∞ (ψ j) := (ψ j).contMDiff.contDiff
  have hψsupport (j : Fin n) : HasCompactSupport (ψ j) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c j) (1 / 2))
      ((subset_tsupport (ψ j)).trans ((hψ j).trans Metric.ball_subset_closedBall))
  choose B hB0 hB using fun j => (hψsupport j).exists_bound_iteratedFDeriv (hψsmooth j) 2
  let Bmax := 1 + ∑ j, B j
  have hBmax : 0 < Bmax := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hB0 j)
  let M := 36 * Bmax
  have hM : 0 < M := mul_pos (by norm_num) hBmax
  refine ⟨n, M, c, Finset.card_pos.mpr hs0, hM, fun j => ?_, ?_⟩
  · have hc := (toCentre j).property
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hc
  intro a q hq
  let f (j : Fin n) (z : Space) := ψ j (z - a) * q z
  let u (j : Fin n) : Space → ℝ := M⁻¹ • f j
  have hψshift (j : Fin n) : ContDiff ℝ 2 (fun z => ψ j (z - a)) :=
    ((hψsmooth j).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp
      (contDiff_id.sub contDiff_const)
  have hf (j : Fin n) : ContDiff ℝ 2 (f j) := (hψshift j).mul hq.contDiff
  refine ⟨u, ?_, fun j b hb => ⟨(hf j).const_smul M⁻¹, ?_, ?_⟩⟩
  · ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u, mul_inv_cancel_left₀ hM.ne']
    change q z = ∑ j, ψ j (z - a) * q z
    by_cases hz : ‖z - a‖ ≤ r
    · have hpart : ∑ j, ψ j (z - a) = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact ψ.sum_eq_one (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hz)
      rw [← Finset.sum_mul, hpart, one_mul]
    · simp only [hq.eq_zero z (lt_of_not_ge hz), mul_zero, Finset.sum_const_zero]
  · intro z hz
    have hz' : z - a ∉ U j := by
      intro hm
      have hdist : dist z (a + c j) < 1 / 2 := by
        simpa only [U, Metric.mem_ball, dist_eq_norm, sub_sub] using hm
      have ht := dist_triangle z (a + c j) b
      rw [dist_comm (a + c j) b] at ht
      rw [dist_eq_norm z b] at ht
      linarith only [hz, hb, hdist, ht]
    have hzero : ψ j (z - a) = 0 := by
      by_contra hne
      exact hz' (hψ j (subset_tsupport _ hne))
    simp only [u, f, Pi.smul_apply, hzero, zero_mul, smul_zero]
  · intro k hk i z
    have hbound (m : ℕ) (hm : m ≤ 2) :
        ‖iteratedFDeriv ℝ m (fun w => ψ j (w - a)) z‖ ≤ Bmax := by
      rw [iteratedFDeriv_comp_sub]
      exact (hB j m hm (z - a)).trans
        ((Finset.single_le_sum (fun t _ => hB0 t) (Finset.mem_univ j)).trans (by dsimp [Bmax]; linarith))
    have hprod : ‖iteratedFDeriv ℝ k (f j) z‖ ≤ M := by
      refine (norm_iteratedFDeriv_mul_le (hψshift j) hq.contDiff z (by exact_mod_cast hk)).trans ?_
      calc
        _ ≤ ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (Bmax * 9) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm' := Finset.mem_range.mp hm
          rw [mul_assoc]
          gcongr
          · exact hbound m (by omega)
          · exact unitTest_deriv_opNorm hq (by omega)
        _ = (2 : ℝ) ^ k * (Bmax * 9) := by
          rw [← Finset.sum_mul]
          norm_cast
          rw [Nat.sum_range_choose]
        _ ≤ M := by
          have hpow : (2 : ℝ) ^ k ≤ 4 :=
            (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
          calc
            _ ≤ 4 * (Bmax * 9) := mul_le_mul_of_nonneg_right hpow (by positivity)
            _ = M := by dsimp [M]; ring
    have hcoord : |coordDeriv i (f j) z| ≤ M := hprod.trans' (by
      simpa only [coordDeriv, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one,
        Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ k (f j) z).le_opNorm (fun t => EuclideanSpace.single (i t) 1))
    change |iteratedFDeriv ℝ k (M⁻¹ • f j) z (fun t => EuclideanSpace.single (i t) 1)| ≤ 1
    rw [iteratedFDeriv_const_smul_apply (hf j |>.of_le (by exact_mod_cast hk) |>.contDiffAt)]
    change |M⁻¹ * coordDeriv i (f j) z| ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le), ← div_eq_inv_mul]
    exact (div_le_one hM).2 hcoord

private def compactTests : Submodule ℝ (Space → ℝ) where
  carrier := {q | ContDiff ℝ 2 q ∧ HasCompactSupport q}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' r _ hu := ⟨hu.1.const_smul r, HasCompactSupport.smul_left hu.2⟩

private def multilinearOnTests {l : ℕ} {T : SourceForm l} (hT : IsMultilinearForm T)
    {h : Space → ℝ} (hh : IsC2Source h) : MultilinearMap ℝ (fun _ : Fin l => compactTests) ℝ where
  toFun q := T h fun i => (q i).val
  map_update_add' := by
    intro inst q i u v
    have hinst : inst = instDecidableEqFin l := Subsingleton.elim _ _
    subst inst
    change T h (Subtype.val ∘ Function.update q i (u + v)) =
      T h (Subtype.val ∘ Function.update q i u) + T h (Subtype.val ∘ Function.update q i v)
    simp only [Function.comp_update, Submodule.coe_add]
    simpa only [one_smul, one_mul] using
      hT h hh (Subtype.val ∘ q) (fun j => (q j).property) i u v 1 1
        u.property.1 u.property.2 v.property.1 v.property.2
  map_update_smul' := by
    intro inst q i r u
    have hinst : inst = instDecidableEqFin l := Subsingleton.elim _ _
    subst inst
    change T h (Subtype.val ∘ Function.update q i (r • u)) =
      r * T h (Subtype.val ∘ Function.update q i u)
    simp only [Function.comp_update, Submodule.coe_smul]
    simpa only [zero_smul, add_zero, zero_mul] using
      hT h hh (Subtype.val ∘ q) (fun j => (q j).property) i u u r 0
        u.property.1 u.property.2 u.property.1 u.property.2


private theorem localTest_compact {r : ℝ} {a : Space} {q : Space → ℝ}
    (hq : IsLocalTest r a q) : HasCompactSupport q :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a r) fun z hz => by
    by_contra hn
    exact hz (hq.eq_zero z (lt_of_not_ge (fun hle => hn (by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hle))))

/-- On a fixed ball, the norm controls each multilinear value, with the
source amplitude evaluated at the centre of the ball. -/
theorem localFormBound (l : ℕ) (hl : 1 ≤ l) (r : ℝ) (hr : 1 ≤ r) :
    ∃ B : ℝ, 0 < B ∧ ∀ (T : SourceForm l), IsMultilinearForm T →
      ∀ (D : ℝ), 0 ≤ D → formNorm T ≤ ENNReal.ofReal D →
        ∀ (h : Space → ℝ), IsC2Source h → ∀ (x : Space) (q : Fin l → Space → ℝ),
          (∀ i, IsLocalTest r x (q i)) →
            |T h q| ≤ B * D * (1 + c2Amplitude h x) ^ (40 * l) := by
  obtain ⟨C, hC, hpoint⟩ := formPointBound l hl
  obtain ⟨n, M, c, hn, hM, hc, hsplit⟩ := split_local_tests r hr
  let B := ((n : ℝ) * M) ^ l * C * (1 + r) ^ (40 * l)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro T hT D hD hnorm h hh x q hq
  choose u hdecomp hu using fun i => hsplit x (q i) (hq i)
  have hunit (i : Fin l) (j : Fin n) : IsUnitTest (x + c j) (u i j) :=
    hu i j _ (by rw [dist_self]; norm_num)
  let L := multilinearOnTests hT hh
  let Q (i : Fin l) : compactTests := ⟨q i, (hq i).contDiff, localTest_compact (hq i)⟩
  let U (i : Fin l) (j : Fin n) : compactTests :=
    ⟨u i j, (hunit i j).contDiff, unitTest_compact (hunit i j)⟩
  have hQ : Q = fun i => ∑ j, M • U i j := by
    funext i
    apply Subtype.ext
    simpa only [Q, U, Submodule.coe_sum, Submodule.coe_smul] using hdecomp i
  have hexpand :
      T h q = ∑ σ : Fin l → Fin n, M ^ l * T h (fun i => u i (σ i)) := by
    change L Q = _
    rw [hQ, L.map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [L.map_smul_univ (fun _ => M) (fun i => U i (σ i))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  have hamp0 : 0 ≤ c2Amplitude h x := c2Amplitude_nonneg h x
  let F := C * (1 + r) ^ (40 * l) * (1 + c2Amplitude h x) ^ (40 * l)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hpiece (σ : Fin l → Fin n) : |T h (fun i => u i (σ i))| ≤ F * D := by
    let a (i : Fin l) := x + c (σ i)
    have hshift (i : Fin l) :
        1 + c2Amplitude h (a i) ≤ (1 + r) * (1 + c2Amplitude h x) := by
      refine (c2Amplitude_shift hh (a i) x).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [a, add_sub_cancel_left, add_le_add_iff_left] using hc (σ i)
    have hsup : 1 + (⨆ i, c2Amplitude h (a i)) ≤
        (1 + r) * (1 + c2Amplitude h x) := by
      have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
      apply (le_sub_iff_add_le').mp
      exact ciSup_le fun i => (le_sub_iff_add_le').mpr (hshift i)
    have hsup0 : 0 ≤ ⨆ i, c2Amplitude h (a i) :=
      Real.iSup_nonneg fun i => c2Amplitude_nonneg h (a i)
    have hdiam : 0 ≤ configDiam a := Metric.diam_nonneg
    have hfac : C / (1 + configDiam a) ^ 400 *
        (1 + ⨆ i, c2Amplitude h (a i)) ^ (40 * l) ≤ F := by
      dsimp [F]
      rw [mul_assoc, ← mul_pow]
      apply mul_le_mul
      · exact div_le_self hC.le (one_le_pow₀ (by linarith))
      · exact pow_le_pow_left₀ (by positivity) hsup _
      · positivity
      · exact hC.le
    have hp := hpoint T hT h a (fun i => u i (σ i)) hh (fun i => hunit i (σ i))
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hF hD)).mp
    rw [ENNReal.ofReal_mul hF]
    exact hp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hfac) hnorm)
  calc
    |T h q| ≤ ∑ σ : Fin l → Fin n, M ^ l * |T h (fun i => u i (σ i))| := by
      rw [hexpand]
      simpa only [abs_mul, abs_of_nonneg (pow_nonneg hM.le _)] using
        Finset.abs_sum_le_sum_abs (fun σ : Fin l → Fin n =>
          M ^ l * T h (fun i => u i (σ i))) Finset.univ
    _ ≤ ∑ _σ : Fin l → Fin n, M ^ l * (F * D) :=
      Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpiece σ) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi_const,
        Fintype.card_fin, Nat.cast_pow]
      dsimp [B, F]
      rw [mul_pow]
      ring

end Phi44Eps.Proofs.FixedRate
