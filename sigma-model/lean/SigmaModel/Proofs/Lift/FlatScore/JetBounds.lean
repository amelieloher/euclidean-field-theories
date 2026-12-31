module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pointwise jet bounds for the flat score

The estimates in L3883–L3900 use ordinary derivatives at the boundary of the
coherence box. The following bounds use germs at the evaluation point.
-/

public section

open Filter Set

namespace SigmaModel.LiftFlatScore

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A common bound on the scalar or vector jet, including its value. -/
structure JetAt (r : ℕ) (f : E → F) (x : E) (B : ℝ) : Prop where
  smooth : ContDiffAt ℝ r f x
  norm_le : ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ B

namespace JetAt

theorem mono {r : ℕ} {f : E → F} {x : E} {A B : ℝ} (h : JetAt r f x A)
    (hAB : A ≤ B) : JetAt r f x B :=
  ⟨h.smooth, fun j hj => (h.norm_le j hj).trans hAB⟩

theorem nonneg {r : ℕ} {f : E → F} {x : E} {B : ℝ} (h : JetAt r f x B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.norm_le 0 (Nat.zero_le _))

theorem congr {r : ℕ} {f g : E → F} {x : E} {B : ℝ} (h : JetAt r f x B)
    (he : g =ᶠ[nhds x] f) : JetAt r g x B := by
  refine ⟨h.smooth.congr_of_eventuallyEq he, fun j hj => ?_⟩
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h.norm_le j hj

theorem const (r : ℕ) (c : F) (x : E) : JetAt r (fun _ => c) x ‖c‖ := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j => simp [iteratedFDeriv_succ_const]

theorem add {r : ℕ} {f g : E → F} {x : E} {A B : ℝ} (hf : JetAt r f x A)
    (hg : JetAt r g x B) : JetAt r (fun y => f y + g y) x (A + B) := by
  refine ⟨hf.smooth.add hg.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.smooth.of_le hj') (hg.smooth.of_le hj')]
  exact (norm_add_le _ _).trans (add_le_add (hf.norm_le j hj) (hg.norm_le j hj))

theorem sub {r : ℕ} {f g : E → F} {x : E} {A B : ℝ} (hf : JetAt r f x A)
    (hg : JetAt r g x B) : JetAt r (fun y => f y - g y) x (A + B) := by
  refine ⟨hf.smooth.sub hg.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (f - g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hf.smooth.of_le hj') (hg.smooth.of_le hj')]
  exact (norm_sub_le _ _).trans (add_le_add (hf.norm_le j hj) (hg.norm_le j hj))

theorem smul {r : ℕ} {f : E → F} {x : E} {B : ℝ} (h : JetAt r f x B) (a : ℝ) :
    JetAt r (fun y => a • f y) x (‖a‖ * B) := by
  refine ⟨contDiffAt_const.smul h.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (a • f) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (h.smooth.of_le hj'), norm_smul]
  exact mul_le_mul_of_nonneg_left (h.norm_le j hj) (norm_nonneg _)

theorem sum {ι : Type*} {r : ℕ} {f : ι → E → F} {x : E} {B : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, JetAt r (f i) x (B i)) :
    JetAt r (fun y => ∑ i ∈ s, f i y) x (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (const r (0 : F) x)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bilinear {r : ℕ} {f : E → F} {g : E → G} {x : E} {A B : ℝ}
    (hf : JetAt r f x A) (hg : JetAt r g x B) (L : F →L[ℝ] G →L[ℝ] H) :
    JetAt r (fun y => L (f y) (g y)) x (2 ^ r * ‖L‖ * A * B) := by
  have hs : ContDiffAt ℝ r (fun y => L (f y) (g y)) x :=
    (L.contDiff.contDiffAt.comp x hf.smooth).clm_apply hg.smooth
  refine ⟨hs, fun j hj => ?_⟩
  obtain ⟨V, hV, hfV⟩ := hf.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨W, hW, hgW⟩ := hg.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUbox, hU, hx⟩ := mem_nhds_iff.mp (inter_mem hV hW)
  have hfj := hfV.mono fun y hy => (hUbox hy).1
  have hgj := hgW.mono fun y hy => (hUbox hy).2
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have hmain := L.norm_iteratedFDerivWithin_le_of_bilinear hfj hgj hU.uniqueDiffOn hx hj'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hs.of_le hj') hx] at hmain
  refine hmain.trans ?_
  have hsum (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U x‖ *
          ‖iteratedFDerivWithin ℝ (j - i) g U x‖ ≤ (j.choose i : ℝ) * A * B := by
    have hi' : i ≤ r := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
    have hk : j - i ≤ r := (Nat.sub_le _ _).trans hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      (hf.smooth.of_le (by exact_mod_cast hi')) hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        (hg.smooth.of_le (by exact_mod_cast hk)) hx]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.norm_le i hi') (by positivity))
      (hg.norm_le (j - i) hk) (norm_nonneg _) (by positivity [hf.nonneg])
  calc
    _ ≤ ‖L‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum) (norm_nonneg L)
    _ = 2 ^ j * ‖L‖ * A * B := by
      simp only [← Finset.sum_mul]
      have hc : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [hc]
      ring
    _ ≤ _ := by gcongr <;> first | exact hf.nonneg | exact hg.nonneg | norm_num

theorem comp {r : ℕ} {f : E → F} {g : F → G} {x : E} {A B : ℝ}
    (hf : JetAt r f x A) (hg : JetAt r g (f x) B) :
    JetAt r (g ∘ f) x (r.factorial * B * (max 1 A) ^ r) := by
  have hs := hg.smooth.comp x hf.smooth
  refine ⟨hs, fun j hj => ?_⟩
  obtain ⟨V, hV, hfV⟩ := hf.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨W, hW, hgW⟩ := hg.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨O, hOW, hO, hy⟩ := mem_nhds_iff.mp hW
  have hVO : V ∩ f ⁻¹' O ∈ nhds x :=
    inter_mem hV (hf.smooth.continuousAt.preimage_mem_nhds (hO.mem_nhds hy))
  obtain ⟨U, hUVO, hU, hx⟩ := mem_nhds_iff.mp hVO
  have hfU := hfV.mono fun y h => (hUVO h).1
  have hgO := hgW.mono hOW
  have hmap : MapsTo f U O := fun y h => (hUVO h).2
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have hmain := norm_iteratedFDerivWithin_comp_le hgO hfU hj'
    hO.uniqueDiffOn hU.uniqueDiffOn hmap hx
    (C := B) (D := max 1 A) (fun i hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
        (hg.smooth.of_le (by exact_mod_cast hi.trans hj)) hy]
      exact hg.norm_le i (hi.trans hj))
    (fun i hi hir => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        (hf.smooth.of_le (by exact_mod_cast hir.trans hj)) hx]
      exact (hf.norm_le i (hir.trans hj)).trans
        ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hs.of_le hj') hx] at hmain
  refine hmain.trans (mul_le_mul ?_ ?_ (by positivity) ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hg.nonneg
  · exact pow_le_pow_right₀ (le_max_left _ _) hj
  · exact mul_nonneg (by positivity) hg.nonneg

theorem linear {r : ℕ} (L : E →L[ℝ] F) (x : E) :
    JetAt r L x (‖L‖ * max 1 ‖x‖) := by
  refine ⟨L.contDiff.contDiffAt, fun j _ => ?_⟩
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (⇑L) = fun _ => L from
      funext fun y => L.fderiv]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)
    | succ j =>
      simp [iteratedFDeriv_succ_const]

theorem affine {r : ℕ} {g : F → G} {x : E} (L : E →L[ℝ] F) (a : F) {A : ℝ}
    (hg : JetAt r g (a + L x) A) : JetAt r (fun y => g (a + L y)) x (A * (max 1 ‖L‖) ^ r) := by
  let f := fun y : F => g (a + y)
  have hf : ContDiffAt ℝ r f (L x) :=
    hg.smooth.comp (L x) (contDiffAt_const.add contDiffAt_id)
  have hcomp : ContDiffAt ℝ r (f ∘ L) x := hf.comp x L.contDiff.contDiffAt
  refine ⟨hcomp, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  obtain ⟨V, hV, hVF⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨O, hOV, hO, hx⟩ := mem_nhds_iff.mp hV
  have hpre := hO.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (hVF.mono hOV) hO.uniqueDiffOn
    hpre.uniqueDiffOn hx (i := j) hj'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn (hf.of_le hj') hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn (hcomp.of_le hj') hx] at h
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ _
  rw [h]
  refine ((iteratedFDeriv ℝ j f (L x)).norm_compContinuousLinearMap_le (fun _ => L)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfn : ‖iteratedFDeriv ℝ j f (L x)‖ ≤ A := by
    simpa [f, iteratedFDeriv_comp_add_left] using hg.norm_le j hj
  refine mul_le_mul hfn ?_ (by positivity) hg.nonneg
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hj)

theorem map {r : ℕ} {f : E → F} {x : E} {A : ℝ} (hf : JetAt r f x A) (L : F →L[ℝ] G) :
    JetAt r (L ∘ f) x (‖L‖ * A) := by
  refine ⟨L.contDiff.contDiffAt.comp x hf.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  rw [L.iteratedFDeriv_comp_left hf.smooth hj']
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hf.norm_le j hj) (norm_nonneg _))

theorem pair {r : ℕ} {f : E → F} {g : E → G} {x : E} {A B : ℝ}
    (hf : JetAt r f x A) (hg : JetAt r g x B) :
    JetAt r (fun y => (f y, g y)) x (max A B) := by
  refine ⟨hf.smooth.prodMk hg.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  rw [iteratedFDeriv_prodMk (hf.smooth.of_le hj') (hg.smooth.of_le hj') le_rfl]
  exact ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left hf.nonneg) fun m => by
    apply max_le
    · exact ((iteratedFDeriv ℝ j f x).le_opNorm m).trans
        (mul_le_mul_of_nonneg_right ((hf.norm_le j hj).trans (le_max_left _ _)) (by positivity))
    · exact ((iteratedFDeriv ℝ j g x).le_opNorm m).trans
        (mul_le_mul_of_nonneg_right ((hg.norm_le j hj).trans (le_max_right _ _)) (by positivity))

theorem mul {r : ℕ} {f g : E → ℝ} {x : E} {A B : ℝ} (hf : JetAt r f x A)
    (hg : JetAt r g x B) : JetAt r (fun y => f y * g y) x (2 ^ r * A * B) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  change JetAt r (fun y => L (f y) (g y)) x _
  refine (hf.bilinear hg L).mono ?_
  have hl : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    simp [L, norm_mul]
  calc
    _ ≤ 2 ^ r * 1 * A * B := by gcongr <;> first | exact hf.nonneg | exact hg.nonneg
    _ = _ := by ring

theorem inner {r : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f g : E → V} {x : E} {A B : ℝ} (hf : JetAt r f x A) (hg : JetAt r g x B) :
    JetAt r (fun y => inner ℝ (f y) (g y)) x (2 ^ r * A * B) := by
  let L : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  change JetAt r (fun y => L (f y) (g y)) x _
  have hl : ‖L‖ ≤ 1 := norm_innerSL_le ℝ
  refine (hf.bilinear hg L).mono ?_
  calc
    _ ≤ 2 ^ r * 1 * A * B := by gcongr <;> first | exact hf.nonneg | exact hg.nonneg
    _ = _ := by ring

theorem smul_fun {r : ℕ} {f : E → ℝ} {g : E → F} {x : E} {A B : ℝ}
    (hf : JetAt r f x A) (hg : JetAt r g x B) :
    JetAt r (fun y => f y • g y) x (2 ^ r * A * B) := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  change JetAt r (fun y => L (f y) (g y)) x _
  have hl : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    simp [L, norm_smul]
  refine (hf.bilinear hg L).mono ?_
  calc
    _ ≤ 2 ^ r * 1 * A * B := by gcongr <;> first | exact hf.nonneg | exact hg.nonneg
    _ = _ := by ring

theorem compact {r : ℕ} {f : E → F} {S : Set E} (hS : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ r f x) : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ S, JetAt r f x B := by
  classical
  have h (j : Fin (r + 1)) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ c := by
    have hcont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j f x‖) S := by
      intro x hx
      exact ((hf x hx).continuousAt_iteratedFDeriv (by
        exact_mod_cast Nat.le_of_lt_succ j.isLt)).norm.continuousWithinAt
    obtain ⟨c, hc⟩ := hS.bddAbove_image hcont
    exact ⟨max 0 c, le_max_left _ _, fun x hx => (hc (mem_image_of_mem _ hx)).trans
      (le_max_right _ _)⟩
  choose c hc h using h
  refine ⟨1 + ∑ j, c j, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hc _),
    fun x hx => ⟨hf x hx, fun j hj => ?_⟩⟩
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (h i x hx).trans ((Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one))

end JetAt

end SigmaModel.LiftFlatScore
