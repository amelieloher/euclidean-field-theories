module

public import SigmaModel.Proofs.Mass.One.Insertion
public import SigmaModel.Proofs.Model.Trace.RowTrace
public import SigmaModel.Proofs.Bg.Oper.Powers.SpectralPowers
public import SigmaModel.Proofs.Bg.Oper.Insertion.Trace
public import SigmaModel.Proofs.Loc.Tiles.Torus

/-! # MassOneBounded, L6219–L6233
Spectral half-power Cauchy–Schwarz and the reflected second moment. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel
namespace MassOneBounded

private theorem reflected_moment {n t w k : ℕ} [NeZero t] [NeZero w]
    (hn : 0 < n) (β : ℝ) (a : ℤ)
    {V : Config (Fin k × ZMod w) n → ℝ} (hV : Measurable V)
    (h₀ : ∀ q, 0 ≤ V q) {C : ℝ} (hC : ∀ q, V q ≤ C) :
    (∫ q, massReadRows a V q *
        V (fun i => q (((a - 1 - i.1.val : ℤ) : ZMod t), i.2))
          ∂torusLaw β t w n) ≤
      ∫ q, massReadRows a V q ^ 2 ∂torusLaw β t w n := by
  let μ := torusLaw β t w n
  let F := massReadRows (t := t) a V
  let R (q : Config (Site t w) n) := q ∘ locBondReflection ((a : ZMod t), 0) 0
  have hR : MeasurePreserving R μ μ := LocTileProof.preserve_reflection hn β _ _
  have hread (q : Config (Site t w) n) :
      F (R q) = V (fun i => q (((a - 1 - i.1.val : ℤ) : ZMod t), i.2)) := by
    apply congrArg V
    funext i
    change q (2 * (a : ZMod t) - 1 - ((a + (i.1.val : ℤ) : ℤ) : ZMod t), i.2) = _
    push_cast
    congr 2
    ring
  simp_rw [← hread]
  have hF : Measurable F := measurable_massReadRows a hV
  have hf : Integrable (fun q => F q ^ 2) μ := by
    refine Integrable.of_bound (hF.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (h₀ _) (hC _) 2
  have hg : Integrable (fun q => F (R q) ^ 2) μ := by
    refine Integrable.of_bound (((hF.comp hR.measurable).pow_const 2).aestronglyMeasurable)
      (C ^ 2) ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (h₀ _) (hC _) 2
  have hfg : Integrable (fun q => F q * F (R q)) μ := by
    refine Integrable.of_bound (hF.mul (hF.comp hR.measurable)).aestronglyMeasurable
      (C ^ 2) ?_
    filter_upwards with q
    have hnF (q) : 0 ≤ F q := h₀ _
    rw [Real.norm_of_nonneg (mul_nonneg (hnF _) (hnF _)), pow_two]
    exact mul_le_mul (hC _) (hC _) (h₀ _) ((hnF q).trans (show F q ≤ C from hC _))
  have hm : (∫ q, F (R q) ^ 2 ∂μ) = ∫ q, F q ^ 2 ∂μ := by
    have he := integral_map hR.measurable.aemeasurable
      ((hF.pow_const 2).aestronglyMeasurable (μ := μ.map R))
    rw [hR.map_eq] at he
    exact he.symm
  have h := integral_mono hfg ((hf.add hg).div_const 2)
    (fun q => show F q * F (R q) ≤ (F q ^ 2 + F (R q) ^ 2) / 2 by
      nlinarith [sq_nonneg (F q - F (R q))])
  rw [integral_div] at h
  change _ ≤ (∫ q, F q ^ 2 + F (R q) ^ 2 ∂μ) / 2 at h
  rw [integral_add hf hg, hm] at h
  linarith

end MassOneBounded

theorem MassOneBounded.proof : MassOneBounded.Stmt := by
  intro n hn β hβ t t' u w k _ _ _ _ ht ht' hu hw hk hkt hkt' hsum a V hV h₀ hbound
  let ν := productUnif (Fin w) n
  let E := Bg.OperatorL2 ν
  obtain ⟨⟨K, hK, _⟩, hTrace⟩ := RowTrace.proof n hn β hβ w hw
  obtain ⟨_, _, ⟨ι, e, ev, he⟩, hT⟩ := hTrace K hK
  obtain ⟨P, hp⟩ := Bg.TraceSpectralPowers.proof E K ι e ev he
  obtain ⟨B, hB, hHS⟩ := MassOneInsertion.proof n hn β hβ t t' u w k ht ht' hu hw hk hkt hkt'
    hsum a V hV h₀ hbound K hK ι e ev P he hp
  have hpow := (Bg.TracePowerLaws.proof E K ι e ev P he hp).1
  obtain ⟨hs, hTr⟩ := hT ι e ev he
  let m : ℝ := (t' : ℝ) - 2 * k + 1
  have hm : 1 ≤ m := by
    have h := (show (2 : ℝ) * k ≤ t' by exact_mod_cast hkt')
    dsimp [m]
    linarith
  have huR : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have hCS := (Bg.TraceHalfPowers.proof E K ι e ev P he hp hs
    ((u : ℝ) / 2) (1 / 2) (m / 2) B
    (by linarith) (by norm_num) (by linarith) (by linarith)).2.2.2.2.2
  have hb : (u : ℝ) / 2 + 1 / 2 + m / 2 = (t : ℝ) - k + 1 := by
    have hsumR : (t' : ℝ) + u = 2 * t := by exact_mod_cast hsum
    dsimp [m]
    linarith
  rw [hb, hB, Complex.norm_real] at hCS
  have hHSu : Bg.hsNormSq e (P ((u : ℝ) / 2)) = partitionFn β u w n := by
    have heq := (Bg.TraceRealPowers.proof E K ι e ev P he hp hs u (by linarith)).2
    rw [hpow u, (hTr u hu).2] at heq
    have hsum' : (∑' i, ev i ^ (u : ℝ)) = partitionFn β u w n := by
      exact (Complex.ofReal_injective heq).symm
    rw [Bg.hsNormSq, ← hsum']
    refine tsum_congr fun i => ?_
    rw [(hp _ (by positivity)).2]
    change ‖((ev i ^ ((u : ℝ) / 2) : ℝ) : ℂ) • e i‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (he i).1.1 _),
      e.orthonormal.norm_eq_one, mul_one, ← Real.rpow_two,
      ← Real.rpow_mul (he i).1.1]
    congr 1
    ring
  change _ ≤ Bg.hsNormSq e (P ((u : ℝ) / 2)) *
    Bg.hsNormSq e (P (1 / 2) * B * P (m / 2)) at hCS
  rw [hHSu, hHS] at hCS
  obtain ⟨C, hC⟩ := hbound
  have hRef := MassOneBounded.reflected_moment (t := t') (by omega) β a hV h₀ hC
  have hZu := (PartitionPositive.proof n (by omega) β u w).2
  have hZt := (PartitionPositive.proof n (by omega) β t w).2
  have hZt' := (PartitionPositive.proof n (by omega) β t' w).2
  have hnonneg : 0 ≤ ∫ q, massReadRows (t := t) a V q ∂torusLaw β t w n :=
    integral_nonneg fun _ => h₀ _
  rw [Real.norm_of_nonneg (mul_nonneg hZt.le hnonneg)] at hCS
  have hSq := hCS.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hRef hZt'.le) hZu.le)
  let I := ∫ q, massReadRows a V q ^ 2 ∂torusLaw β t' w n
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hroot := Real.sqrt_le_sqrt hSq
  rw [Real.sqrt_sq (mul_nonneg hZt.le hnonneg)] at hroot
  have hr : partitionFn β u w n * (partitionFn β t' w n * I) =
      (partitionFn β t' w n * partitionFn β u w n) * I := by ring
  change _ ≤ Real.sqrt (partitionFn β u w n * (partitionFn β t' w n * I)) at hroot
  rw [hr, Real.sqrt_mul (mul_nonneg hZt'.le hZu.le)] at hroot
  change _ ≤ _ / _ * Real.sqrt I
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hZt).2 (by simpa [mul_comm] using hroot)

end SigmaModel
