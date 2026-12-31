module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.Foundations.Fnd.Cumul.Insert
import Phi44.Proofs.Foundations.Fnd.Cumul.Map
import Phi44.Proofs.Foundations.Fnd.Cumul.TiltedMean
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Differentiating the partition formula adds the derivative of the tilt
as one observable, as used at paper lines 1421–1425. -/

open Finset Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

private theorem eq_map_succ_of_zero_notMem {l : ℕ} (B : Finset (Fin (l + 1))) (h : 0 ∉ B) :
    ∃ C : Finset (Fin l), C.map (Fin.succEmb l) = B := by
  refine ⟨univ.filter (fun i => i.succ ∈ B), ?_⟩
  ext i
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.coe_succEmb]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    refine Fin.cases (fun hi0 => (h hi0).elim) (fun j hj => ⟨j, hj, rfl⟩) i hi

private theorem partitionSum_cons {Ω : Type*} [MeasurableSpace Ω] {l : ℕ} (hl : 1 ≤ l)
    (μ : Measure Ω) (F : Fin l → Ω → ℝ) (G : Ω → ℝ) :
    jointCumulant μ (Fin.cons G F) =
      ∑ P : Finpartition (univ : Finset (Fin l)),
        (-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial *
          ∑ B ∈ P.parts, ((∫ x, G x * ∏ j ∈ B, F j x ∂μ) -
            (∫ x, G x ∂μ) * (∫ x, ∏ j ∈ B, F j x ∂μ)) *
              ∏ C ∈ P.parts.erase B, ∫ x, ∏ j ∈ C, F j x ∂μ := by
  classical
  let s := (univ : Finset (Fin l)).map (Fin.succEmb l)
  have h0 : 0 ∉ s := by simp [s, Finset.mem_map]
  have hs : s.Nonempty := map_nonempty.mpr ⟨⟨0, hl⟩, mem_univ _⟩
  have hunn : insert 0 s = univ := by
    ext i
    refine Fin.cases (by simp) (fun j => ?_) i
    exact iff_of_true (mem_insert_of_mem (Finset.mem_map.mpr ⟨j, mem_univ j, rfl⟩)) (mem_univ _)
  let M (B : Finset (Fin (l + 1))) := ∫ x, ∏ j ∈ B, (Fin.cons G F : Fin (l + 1) → Ω → ℝ) j x ∂μ
  have hbase (B : Finset (Fin l)) : M (B.map (Fin.succEmb l)) = ∫ x, ∏ j ∈ B, F j x ∂μ := by
    simp only [M, prod_map, Fin.coe_succEmb, Fin.cons_succ]
  have hadd (B : Finset (Fin l)) : M (insert 0 (B.map (Fin.succEmb l))) =
      ∫ x, G x * ∏ j ∈ B, F j x ∂μ := by
    have hz : (0 : Fin (l + 1)) ∉ B.map (Fin.succEmb l) := fun h =>
      h0 (map_subset_map.mpr (subset_univ B) h)
    simp only [M, prod_insert hz, prod_map, Fin.coe_succEmb, Fin.cons_zero, Fin.cons_succ]
  change (∑ P : Finpartition (univ : Finset (Fin (l + 1))), _ * ∏ B ∈ P.parts, M B) = _
  rw [← hunn, partitionSum_insert h0 hs]
  symm
  apply Fintype.sum_equiv (finpartitionMapEquiv (Fin.succEmb l))
  intro P
  rw [finpartitionMapEquiv_parts]
  rw [card_map, sum_map]
  congr 1
  apply sum_congr rfl
  intro B _
  rw [← map_erase, prod_map]
  change ((∫ x, G x * ∏ j ∈ B, F j x ∂μ) -
      (∫ x, G x ∂μ) * (∫ x, ∏ j ∈ B, F j x ∂μ)) *
      (∏ C ∈ P.parts.erase B, ∫ x, ∏ j ∈ C, F j x ∂μ) =
    (M (insert 0 (B.map (Fin.succEmb l))) - M {0} * M (B.map (Fin.succEmb l))) *
      ∏ C ∈ P.parts.erase B, M (C.map (Fin.succEmb l))
  simp only [hbase, hadd]
  simp only [M, prod_singleton, Fin.cons_zero]

public theorem jointCumulantHasDerivWithinAtFamily : JointCumulant.hasDerivWithinAt_family.Stmt := by
  intro Ω _ μ _ l Φ Φ' F U t hl hμ hU ht hmΦ hmΦ' hmF hdΦ
  rintro ⟨ε, hε, hb⟩
  let V := U ∩ Metric.ball t ε
  let ν (s : ℝ) := μ.tilted (fun x => -Φ s x)
  let A (B : Finset (Fin l)) (x : Ω) : ℝ := ∏ j ∈ B, F j x
  let Z (s : ℝ) (x : Ω) := Real.exp (-Φ s x)
  have htV : t ∈ V := ⟨ht, Metric.mem_ball_self hε⟩
  have hnear : ∀ᶠ s in 𝓝[U] t, s ∈ V :=
    (show ∀ᶠ s in 𝓝[U] t, s ∈ U from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε))
  choose G hG hbd using hb
  have habs (B : Finset (Fin l)) (x : Ω) : |A B x| = ∏ j ∈ B, |F j x| := by
    change absHom (∏ j ∈ B, F j x) = _
    rw [map_prod]
    rfl
  have hme (B : Finset (Fin l)) : Measurable (A B) := Finset.measurable_prod _ (fun j _ => hmF j)
  have hmajor (B : Finset (Fin l)) (s : ℝ) (hs : s ∈ V) (x : Ω) :
      Z s x * (1 + |Φ' s x|) * |A B x| ≤ G B x := by
    rw [habs]
    exact hbd B s hs.1 (by simpa only [Metric.mem_ball, Real.dist_eq] using hs.2) x
  have hw (s : ℝ) : Measurable (Z s) := (hmΦ s).neg.exp
  have hbound (B : Finset (Fin l)) (s : ℝ) (hs : s ∈ V) (x : Ω) :
      Z s x * |A B x| ≤ G B x ∧ Z s x * (|Φ' s x| * |A B x|) ≤ G B x := by
    have hp : 0 ≤ Z s x := (Real.exp_pos _).le
    have h := hmajor B s hs x
    constructor
    · exact (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hp (by simp)) (abs_nonneg _)).trans h
    · rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hp) (abs_nonneg _)).trans h
  have hi (B : Finset (Fin l)) (s : ℝ) (hs : s ∈ V) : Integrable (fun x => Z s x * A B x) μ :=
    (hG B).mono' ((hw s).mul (hme B)).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact (hbound B s hs x).1)
  have hiP (B : Finset (Fin l)) : Integrable (fun x => Z t x * (Φ' t x * A B x)) μ :=
    (hG B).mono' ((hw t).mul ((hmΦ' t).mul (hme B))).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, abs_mul]
      exact (hbound B t htV x).2)
  have hiZ (s : ℝ) (hs : s ∈ V) : Integrable (Z s) μ := by
    simpa only [A, prod_empty, mul_one] using hi ∅ s hs
  have hnz : NeZero μ := ⟨hμ⟩
  have hp (s : ℝ) (hs : s ∈ V) : 0 < ∫ x, Z s x ∂μ := integral_exp_pos (hiZ s hs)
  have hiA (s : ℝ) (hs : s ∈ V) (B : Finset (Fin l)) : Integrable (A B) (ν s) :=
    (integrable_tilted_iff (hiZ s hs) _).2 (hi B s hs)
  have hiPA (B : Finset (Fin l)) : Integrable (fun x => Φ' t x * A B x) (ν t) :=
    (integrable_tilted_iff (hiZ t htV) _).2 (hiP B)
  refine ⟨hnear.mono (fun s hs => ⟨⟨hiZ s hs, hp s hs⟩, hiA s hs⟩),
    ⟨hiZ t htV, hp t htV⟩, ?_, ?_⟩
  · intro B
    by_cases hz : 0 ∈ B
    · obtain ⟨C, hC⟩ := eq_map_succ_of_zero_notMem (B.erase 0) (notMem_erase _ _)
      have hzero : (0 : Fin (l + 1)) ∉ C.map (Fin.succEmb l) := by
        rw [hC]
        exact notMem_erase _ _
      rw [← insert_erase hz, ← hC]
      simpa only [prod_insert hzero, prod_map, Fin.cons_zero, Fin.coe_succEmb, Fin.cons_succ]
        using hiPA C
    · obtain ⟨C, rfl⟩ := eq_map_succ_of_zero_notMem B hz
      simpa only [prod_map, Fin.coe_succEmb, Fin.cons_succ] using hiA t htV C
  · have hd (B : Finset (Fin l)) :
        HasDerivWithinAt (fun s => ∫ x, A B x ∂(ν s))
          (-((∫ x, Φ' t x * A B x ∂(ν t)) -
            (∫ x, Φ' t x ∂(ν t)) * (∫ x, A B x ∂(ν t)))) U t := by
      have hh := tiltedMeanHasDerivWithinAtFamily Ω μ Φ Φ' (fun _ => A B) (fun _ _ => 0) U t
        hμ hU ht hmΦ hmΦ' (fun _ => hme B) (fun _ => measurable_const) hdΦ
        (fun x s _ => (hasDerivAt_const s (A B x)).hasDerivWithinAt) ?_
      · simpa only [jointCumulant_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          integral_zero, zero_sub] using hh.2.2.2.2
      · refine ⟨ε, hε, fun x => G ∅ x + G B x, (hG ∅).add (hG B), ?_⟩
        intro s hs hsε x
        have hV : s ∈ V := ⟨hs, by simpa only [Metric.mem_ball, Real.dist_eq] using hsε⟩
        have h1 := hmajor ∅ s hV x
        simp only [A, prod_empty, abs_one, mul_one] at h1
        change Z s x * ((1 + |Φ' s x|) * (1 + |A B x|) + |(0 : ℝ)|) ≤ _
        rw [abs_zero, add_zero, ← mul_assoc, mul_add, mul_one]
        exact add_le_add h1 (hmajor B s hV x)
    rw [partitionSum_cons hl]
    unfold jointCumulant
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← neg_mul]
    apply HasDerivWithinAt.fun_sum
    intro P _
    have h := (HasDerivWithinAt.fun_finsetProd (u := P.parts) (fun B _ => hd B)).const_mul
      ((-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial)
    convert h using 1
    rw [mul_sum]
    apply sum_congr rfl
    intro B _
    simp only [smul_eq_mul, A, ν]
    ring

end Phi44.Proofs
