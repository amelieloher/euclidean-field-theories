module

public import Phi44Eps.Statements.S9.Forms
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Amplitudes and norms of source forms

The shift estimate on a torus is e.src.shift (paper lines 2794–2797).
The norm uses the continuous change of the source amplitude with the centre,
and the ability to translate unit tests (lines 3087–3099). For e.src.point
(lines 3103–3106), a fixed smooth partition of the unit ball gives localized
test functions. Each tuple of localized tests is admissible on a box of
pinned centres with a positive volume that depends only on the order.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Manifold ContDiff
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

private theorem torusNorm_triangle {N : ℕ} (u v : TorusSite N) :
    torusNorm (u + v) ≤ torusNorm u + torusNorm v := by
  have hrep (i : Fin 3) :
      (torusRep (u + v) i).natAbs ≤ (torusRep u i + torusRep v i).natAbs := by
    simp only [torusRep, Pi.add_apply, Int.natAbs_neg, ← neg_add]
    simpa only [neg_add, add_comm (-v i) (-u i)] using ZMod.natAbs_valMinAbs_add_le (-u i) (-v i)
  have hcoord (i : Fin 3) :
      |(torusRep (u + v) i : ℝ)| ≤ |((torusRep u i + torusRep v i : ℤ) : ℝ)| := by
    exact_mod_cast (show |torusRep (u + v) i| ≤ |torusRep u i + torusRep v i| by
      simp only [Int.abs_eq_natAbs]
      exact_mod_cast hrep i)
  have hmin : torusNorm (u + v) ≤ siteNorm (torusRep u + torusRep v) := by
    unfold torusNorm
    rw [siteNorm_eq, siteNorm_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.mpr (hcoord i))
  refine hmin.trans ?_
  have hsum : siteToSpace (torusRep u + torusRep v) =
      siteToSpace (torusRep u) + siteToSpace (torusRep v) := by
    ext i
    simp [siteToSpace]
  simpa only [torusNorm, siteNorm, hsum] using
    norm_add_le (siteToSpace (torusRep u)) (siteToSpace (torusRep v))

/-- Moving the point of view changes the torus amplitude by the factor in e.src.shift. -/
public theorem torusAmplitudeShift : TorusAmplitudeShift.Stmt := by
  intro N _ ε R h x y hR
  apply one_add_amplitudeFrom_le hR (norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)
  · intro z
    change torusNorm (z - y) ≤ torusNorm (x - y) + torusNorm (z - x)
    simpa only [sub_add_sub_cancel, add_comm (torusNorm (z - x))] using
      torusNorm_triangle (z - x) (x - y)
  · exact (Set.finite_range _).bddAbove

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

private theorem continuous_c2Amplitude {h : Space → ℝ} (hh : IsC2Source h) :
    Continuous (c2Amplitude h) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hc : ContinuousAt (fun b : Space => 1 + ‖b - a‖) a := by fun_prop
  have hlow (b : Space) : (1 + c2Amplitude h a) / (1 + ‖b - a‖) - 1 ≤ c2Amplitude h b := by
    have hs := c2Amplitude_shift hh a b
    rw [norm_sub_rev a b] at hs
    apply (sub_le_iff_le_add).2
    exact (div_le_iff₀ (by positivity)).2 (by simpa only [add_comm, mul_comm] using hs)
  have hupp (b : Space) : c2Amplitude h b ≤ (1 + ‖b - a‖) * (1 + c2Amplitude h a) - 1 := by
    linarith only [c2Amplitude_shift hh b a]
  have hl : ContinuousAt (fun b : Space => (1 + c2Amplitude h a) / (1 + ‖b - a‖) - 1) a :=
    (continuousAt_const.div hc (by simp)).sub continuousAt_const
  have hu : ContinuousAt (fun b : Space => (1 + ‖b - a‖) * (1 + c2Amplitude h a) - 1) a :=
    (hc.mul continuousAt_const).sub continuousAt_const
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hl.tendsto) (by simpa using hu.tendsto) hlow hupp

private theorem unitTest_comp_sub {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) (v : Space) :
    IsUnitTest (a + v) (fun z => q (z - v)) where
  contDiff := hq.contDiff.comp (contDiff_id.sub contDiff_const)
  eq_zero z hz := hq.eq_zero _ (by simpa only [sub_sub, add_comm v a] using hz)
  bound k hk i z := by
    simpa only [coordDeriv, iteratedFDeriv_comp_sub] using hq.bound k hk i (z - v)

private theorem unitTest_compact {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) :
    HasCompactSupport q :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a 1) fun z hz => by
    by_contra h
    exact hz (hq.eq_zero z (lt_of_not_ge (fun hle => h (by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hle))))

private theorem continuous_max_c2Amplitude {l : ℕ} {h : Space → ℝ} (hh : IsC2Source h) (x : Space) :
    Continuous (fun a : Fin l → Space => ⨆ i, c2Amplitude h (x + a i)) := by
  cases l with
  | zero =>
    have hzero (a : Fin 0 → Space) : (⨆ i, c2Amplitude h (x + a i)) = 0 := by
      rw [iSup_of_empty']; exact Real.sSup_empty
    simpa only [hzero] using
      (continuous_const : Continuous (fun _ : Fin 0 → Space => (0 : ℝ)))
  | succ l =>
    rw [show (fun a : Fin (l + 1) → Space => ⨆ i, c2Amplitude h (x + a i)) =
        fun a => Finset.univ.sup' Finset.univ_nonempty (fun i => c2Amplitude h (x + a i)) from
      funext fun _ => (Finset.sup'_univ_eq_ciSup _).symm]
    exact Continuous.finset_sup'_apply _ fun i _ =>
      (continuous_c2Amplitude hh).comp (continuous_const.add (continuous_apply i))

private theorem le_formSup {l : ℕ} (T : SourceForm l) (a : Fin l → Space) (x : Space)
    (h : Space → ℝ) (hh : IsC2Source h) (q : Fin l → Space → ℝ)
    (hq : ∀ i, IsUnitTest (x + a i) (q i)) :
    ENNReal.ofReal (|T h q| / (1 + ⨆ i, c2Amplitude h (x + a i)) ^ (40 * l)) ≤ formSup T a := by
  unfold formSup
  refine le_iSup_of_le x (le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le q ?_)))
  exact le_iSup (fun _ : ∀ i, IsUnitTest (x + a i) (q i) =>
    ENNReal.ofReal (|T h q| / (1 + ⨆ i, c2Amplitude h (x + a i)) ^ (40 * l))) hq

/-- The supremum defining the norm is lower semicontinuous in the centres. -/
public theorem formSupMeasurable : FormSupMeasurable.Stmt := by
  intro l T hcont a r hr
  unfold formSup at hr
  simp only [lt_iSup_iff] at hr
  obtain ⟨x, h, hh, q, hq, hr⟩ := hr
  let f (b : Fin l → Space) :=
    ENNReal.ofReal (|T h (fun i z => q i (z - (b i - a i)))| /
      (1 + ⨆ i, c2Amplitude h (x + b i)) ^ (40 * l))
  have hfcont : Continuous f := by
    have hv : Continuous (fun b : Fin l → Space => fun i => b i - a i) :=
      continuous_pi fun i => (continuous_apply i).sub continuous_const
    have hn : Continuous (fun b : Fin l → Space => T h (fun i z => q i (z - (b i - a i)))) :=
       (hcont h hh q (fun i => ⟨(hq i).contDiff, unitTest_compact (hq i)⟩)).comp hv
    apply ENNReal.continuous_ofReal.comp
    refine hn.abs.div ((continuous_const.add (continuous_max_c2Amplitude hh x)).pow _) fun b => ?_
    have hnon : 0 ≤ ⨆ i, c2Amplitude h (x + b i) :=
      Real.iSup_nonneg fun i => c2Amplitude_nonneg h (x + b i)
    positivity
  have hfa : r < f a := by simpa only [f, sub_self, sub_zero] using hr
  filter_upwards [hfcont.continuousAt.eventually (eventually_gt_nhds hfa)] with b hb
  refine hb.trans_le (le_formSup T b x h hh _ fun i => ?_)
  rw [show x + b i = (x + a i) + (b i - a i) by abel]
  exact unitTest_comp_sub (hq i) _

/-- The basis expansion converts the paper's coordinate bounds into operator norm bounds. -/
private theorem unitTest_deriv_opNorm {a z : Space} {q : Space → ℝ} (hq : IsUnitTest a q)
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
private theorem split_unit_tests :
    ∃ (n : ℕ) (M : ℝ) (c : Fin n → Space), 0 < n ∧ 0 < M ∧ (∀ j, ‖c j‖ ≤ 1) ∧
      ∀ (a : Space) (q : Space → ℝ), IsUnitTest a q →
        ∃ u : Fin n → Space → ℝ, q = (∑ j, M • u j) ∧
          ∀ j b, dist b (a + c j) < 1 / 2 → IsUnitTest b (u j) := by
  classical
  let K := Metric.closedBall (0 : Space) 1
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Space) 1).elim_finite_subcover
    (fun c : K => Metric.ball (c : Space) (1 / 2)) (fun _ => Metric.isOpen_ball) (by
      intro z hz
      exact mem_iUnion_of_mem ⟨z, hz⟩ (Metric.mem_ball_self (by norm_num)))
  have hs0 : s.Nonempty := by
    obtain ⟨j, hj, _⟩ := mem_iUnion₂.1 (hs (Metric.mem_closedBall_self (by norm_num)))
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
    by_cases hz : ‖z - a‖ ≤ 1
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

private def centresBox {l : ℕ} (c : Fin (l + 1) → Space) : Set (Fin (l + 1) → Space) :=
  univ.pi fun i => if i.val = 0 then {0} else Metric.ball (c i - c 0) (1 / 2)

private def centresBoxMass (l : ℕ) : ℝ≥0∞ :=
  ∏ i : Fin (l + 1), if i.val = 0 then 1 else volume (Metric.ball (0 : Space) (1 / 2))

private theorem centresBox_measurable {l : ℕ} (c : Fin (l + 1) → Space) :
    MeasurableSet (centresBox c) := by
  apply MeasurableSet.pi countable_univ
  intro i _
  split
  · exact measurableSet_singleton _
  · exact Metric.isOpen_ball.measurableSet

private theorem centresBox_measure {l : ℕ} (c : Fin (l + 1) → Space) :
    pinnedVolume (l + 1) (centresBox c) = centresBoxMass l := by
  have instAmplitudePinnedSigma (i : Fin (l + 1)) :
      SigmaFinite (if i.val = 0 then Measure.dirac (0 : Space) else volume) := by
    split <;> infer_instance
  rw [centresBox, pinnedVolume, Measure.pi_pi, centresBoxMass]
  refine Finset.prod_congr rfl fun i _ => ?_
  split
  · simp
  · exact Measure.addHaar_ball_center volume _ _

private theorem centresBoxMass_toReal_pos (l : ℕ) : 0 < (centresBoxMass l).toReal := by
  apply ENNReal.toReal_pos_iff.mpr
  constructor
  · apply pos_iff_ne_zero.mpr
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    split
    · exact one_ne_zero
    · exact (Metric.measure_ball_pos volume _ (by norm_num)).ne'
  · apply ENNReal.prod_lt_top
    intro i _
    split
    · exact ENNReal.one_lt_top
    · exact measure_ball_lt_top

private theorem centresBoxMass_ne_top (l : ℕ) : centresBoxMass l ≠ ⊤ :=
  (ENNReal.toReal_pos_iff.mp (centresBoxMass_toReal_pos l)).2.ne

private theorem centresBox_close {l : ℕ} {c b : Fin (l + 1) → Space}
    (hb : b ∈ centresBox c) (i : Fin (l + 1)) :
    dist (c 0 + b i) (c i) < 1 / 2 := by
  have hi := hb i (mem_univ i)
  by_cases hz : i.val = 0
  · have hzero : i = 0 := Fin.ext hz
    subst i
    have h : b 0 = 0 := by simpa only [Fin.val_zero, ite_eq_left, mem_singleton_iff] using hi
    simp only [h, add_zero, dist_self]
    norm_num
  · simp only [ite_eq_right hz, Metric.mem_ball, dist_eq_norm] at hi
    simpa only [dist_eq_norm, sub_sub, sub_sub_eq_add_sub, add_comm] using hi

/-- Integrate a single localized test tuple over a box of admissible centres. -/
private theorem localized_form_bound {l : ℕ} (T : SourceForm (l + 1)) (h : Space → ℝ)
    (hh : IsC2Source h) (a c : Fin (l + 1) → Space) (u : Fin (l + 1) → Space → ℝ)
    (hc : ∀ i, dist (c i) (a i) ≤ 1)
    (hu : ∀ i y, dist y (c i) < 1 / 2 → IsUnitTest y (u i)) :
    ENNReal.ofReal |T h u| ≤
      ENNReal.ofReal
        ((5 ^ 400 * 3 ^ (40 * (l + 1)) / (centresBoxMass l).toReal) /
          (1 + configDiam a) ^ 400 * (1 + ⨆ i, c2Amplitude h (a i)) ^ (40 * (l + 1))) *
        formNorm T := by
  let k := 40 * (l + 1)
  let A := 1 + ⨆ i, c2Amplitude h (a i)
  let D := 1 + configDiam a
  let V := (centresBoxMass l).toReal
  let P : ℝ := 5 ^ 400
  let r : ℝ := D ^ 400 / (P * (3 * A) ^ k)
  let F : ℝ := (P * 3 ^ k / V) / D ^ 400 * A ^ k
  have hP : 0 < P := pow_pos (by norm_num) _
  have hA : 0 < A := add_pos_of_pos_of_nonneg one_pos
    (Real.iSup_nonneg fun i => c2Amplitude_nonneg h (a i))
  have hD : 0 < D := add_pos_of_pos_of_nonneg one_pos Metric.diam_nonneg
  have hV : 0 < V := centresBoxMass_toReal_pos l
  let g (b : Fin (l + 1) → Space) := ENNReal.ofReal ((1 + configDiam b) ^ 400) * formSup T b
  have hlocal (b : Fin (l + 1) → Space) (hb : b ∈ centresBox c) :
      ENNReal.ofReal (r * |T h u|) ≤ g b := by
    let x := c 0
    have hnear (i : Fin (l + 1)) : dist (x + b i) (a i) ≤ 2 := by
      have htri := dist_triangle (x + b i) (c i) (a i)
      linarith only [htri, centresBox_close hb i, hc i]
    have hdiam : configDiam a ≤ configDiam b + 4 := by
      apply Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg (by norm_num))
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      have hmid : dist (x + b i) (x + b j) ≤ configDiam b := by
        have hdist : dist (x + b i) (x + b j) = dist (b i) (b j) := by
          simp only [dist_eq_norm, add_sub_add_left_eq_sub]
        rw [hdist]
        exact Metric.dist_le_diam_of_mem (Set.finite_range b).isBounded (mem_range_self i) (mem_range_self j)
      have hi := dist_triangle (a i) (x + b i) (a j)
      rw [dist_comm (a i) (x + b i)] at hi
      change _ ≤ configDiam b + 4
      linarith only [hi, dist_triangle (x + b i) (x + b j) (a j), hmid, hnear i, hnear j]
    let Ab := 1 + ⨆ i, c2Amplitude h (x + b i)
    have hAb : 0 < Ab := add_pos_of_pos_of_nonneg one_pos
      (Real.iSup_nonneg fun i => c2Amplitude_nonneg h (x + b i))
    have hamp : Ab ≤ 3 * A := by
      apply (le_sub_iff_add_le').1
      refine ciSup_le fun i => (le_sub_iff_add_le').2 ?_
      calc
        1 + c2Amplitude h (x + b i) ≤ (1 + ‖x + b i - a i‖) * (1 + c2Amplitude h (a i)) :=
          c2Amplitude_shift hh _ _
        _ ≤ 3 * A := by
          apply mul_le_mul
          · rw [← dist_eq_norm]
            linarith only [hnear i]
          · exact add_le_add le_rfl (le_ciSup (Set.finite_range (fun j => c2Amplitude h (a j))).bddAbove i)
          · exact add_nonneg zero_le_one (c2Amplitude_nonneg _ _)
          · norm_num
    have hdPow : D ^ 400 / 5 ^ 400 ≤ (1 + configDiam b) ^ 400 := by
      rw [← div_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hnon := Metric.diam_nonneg (s := range b)
      dsimp [D, configDiam] at *
      linarith only [hdiam, hnon]
    have haPow : |T h u| / (3 * A) ^ k ≤ |T h u| / Ab ^ k :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hAb _) (pow_le_pow_left₀ hAb.le hamp _)
    have hDb : 0 ≤ (1 + configDiam b) ^ 400 :=
      pow_nonneg (add_nonneg zero_le_one Metric.diam_nonneg) _
    calc
      ENNReal.ofReal (r * |T h u|) =
          ENNReal.ofReal ((D ^ 400 / P) * (|T h u| / (3 * A) ^ k)) := by
        dsimp only [r]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ac_rfl
      _ ≤ ENNReal.ofReal ((1 + configDiam b) ^ 400 * (|T h u| / Ab ^ k)) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul hdPow haPow (div_nonneg (abs_nonneg _) (pow_nonneg (by positivity) _)) hDb)
      _ ≤ g b := by
        rw [ENNReal.ofReal_mul hDb]
        exact mul_le_mul_right (le_formSup T b x h hh u (fun i => hu i _ (centresBox_close hb i))) _
  have hI : ENNReal.ofReal (r * |T h u|) * centresBoxMass l ≤ formNorm T := by
    rw [← centresBox_measure c, ← setLIntegral_const]
    exact (setLIntegral_mono' (centresBox_measurable c) hlocal).trans
      (setLIntegral_le_lintegral (centresBox c) g)
  change _ ≤ ENNReal.ofReal F * _
  refine le_trans ?_ (mul_le_mul_right hI (ENNReal.ofReal F))
  have hcancel : F * (r * |T h u|) * V = |T h u| := by
    dsimp only [F, r]
    rw [mul_pow]
    field_simp [hP.ne', hV.ne', hD.ne', hA.ne']
  have hr0 : 0 ≤ r := div_nonneg (pow_nonneg hD.le _) (mul_nonneg hP.le (pow_nonneg (by positivity) _))
  have hF0 : 0 ≤ F := mul_nonneg
    (div_nonneg (div_nonneg (mul_nonneg hP.le (pow_nonneg (by norm_num) _)) hV.le) (pow_nonneg hD.le _))
    (pow_nonneg hA.le _)
  rw [← ENNReal.ofReal_toReal (centresBoxMass_ne_top l), ← mul_assoc, ← ENNReal.ofReal_mul hF0,
    ← ENNReal.ofReal_mul (mul_nonneg hF0 (mul_nonneg hr0 (abs_nonneg _))), hcancel]

/-- The weighted integrated norm bounds a form evaluated on any tuple of unit tests. -/
public theorem formPointBound : FormPointBound.Stmt := by
  intro l hl
  cases l with
  | zero => omega
  | succ l =>
    obtain ⟨n, M, c, hn, hM, hc, hsplit⟩ := split_unit_tests
    let B : ℝ := 5 ^ 400 * 3 ^ (40 * (l + 1)) / (centresBoxMass l).toReal
    have hB : 0 < B := div_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))
      (centresBoxMass_toReal_pos l)
    let C : ℝ := ((n : ℝ) * M) ^ (l + 1) * B
    refine ⟨C, by positivity, ?_⟩
    intro T hT h a q hh hq
    choose u hdecomp hu using fun i => hsplit (a i) (q i) (hq i)
    have hunit (i : Fin (l + 1)) (j : Fin n) : IsUnitTest (a i + c j) (u i j) :=
      hu i j _ (by rw [dist_self]; norm_num)
    let L := multilinearOnTests hT hh
    let Q (i : Fin (l + 1)) : compactTests := ⟨q i, (hq i).contDiff, unitTest_compact (hq i)⟩
    let U (i : Fin (l + 1)) (j : Fin n) : compactTests :=
      ⟨u i j, (hunit i j).contDiff, unitTest_compact (hunit i j)⟩
    have hQ : Q = fun i => ∑ j, M • U i j := by
      funext i
      apply Subtype.ext
      simpa only [Q, U, Submodule.coe_sum, Submodule.coe_smul] using hdecomp i
    have hexpand :
        T h q = ∑ σ : Fin (l + 1) → Fin n, M ^ (l + 1) * T h (fun i => u i (σ i)) := by
      change L Q = _
      rw [hQ, L.map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [L.map_smul_univ (fun _ => M) (fun i => U i (σ i))]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rfl
    let F : ℝ := B / (1 + configDiam a) ^ 400 * (1 + ⨆ i, c2Amplitude h (a i)) ^ (40 * (l + 1))
    have hpiece (σ : Fin (l + 1) → Fin n) :
        ENNReal.ofReal |T h (fun i => u i (σ i))| ≤ ENNReal.ofReal F * formNorm T := by
      apply localized_form_bound T h hh a (fun i => a i + c (σ i))
      · intro i
        simpa only [dist_eq_norm, add_sub_cancel_left] using hc (σ i)
      · exact fun i y hy => hu i (σ i) y hy
    calc
      ENNReal.ofReal |T h q| ≤
          ∑ σ : Fin (l + 1) → Fin n, ENNReal.ofReal (M ^ (l + 1) * |T h (fun i => u i (σ i))|) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [hexpand]
        simpa only [abs_mul, abs_of_nonneg (pow_nonneg hM.le _)] using
          Finset.abs_sum_le_sum_abs (fun σ : Fin (l + 1) → Fin n =>
            M ^ (l + 1) * T h (fun i => u i (σ i))) Finset.univ
      _ ≤ ∑ _σ : Fin (l + 1) → Fin n, ENNReal.ofReal (M ^ (l + 1) * F) * formNorm T := by
        refine Finset.sum_le_sum fun σ _ => ?_
        simp only [ENNReal.ofReal_mul (pow_nonneg hM.le _), mul_assoc]
        exact mul_le_mul_right (hpiece σ) _
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi_const,
          Fintype.card_fin]
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        have hfactor :
            ((n ^ (l + 1) : ℕ) : ℝ) * (M ^ (l + 1) * F) =
              C / (1 + configDiam a) ^ 400 * (1 + ⨆ i, c2Amplitude h (a i)) ^ (40 * (l + 1)) := by
          simp only [Nat.cast_pow, C, F, mul_pow, div_eq_mul_inv, mul_assoc]
        rw [hfactor]

end Phi44Eps.Proofs
