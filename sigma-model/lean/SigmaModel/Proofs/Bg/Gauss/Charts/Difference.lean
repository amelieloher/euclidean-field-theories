module

public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The jet comparison `JetNormCompDifference` at L7073–7078.
The mean value estimate supplies order zero. Differentiating the chain rule
propagates the estimate to higher orders. -/

public section

open Filter Set

namespace SigmaModel.Bg

universe u v w

open ChartEstimates

private noncomputable def differenceConstant : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + ∑ i : Fin (n + 1),
      (n.choose i : ℝ) * (differenceConstant i + (i : ℕ).factorial)
termination_by n => n
decreasing_by
  exact i.isLt

private theorem differenceConstant_pos (n : ℕ) : 0 < differenceConstant n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [differenceConstant]
    | succ n =>
      rw [differenceConstant]
      have h : ∀ i : Fin (n + 1), 0 < differenceConstant i :=
        fun i => ih i i.isLt
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun i _ => by have := h i; positivity)

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem eventuallyDerivativeDifference {n : ℕ} {g h : U → V} {f : V → W} {x : U}
    (hg : ContDiffAt ℝ (n + 1 : ℕ) g x) (hh : ContDiffAt ℝ (n + 1 : ℕ) h x)
    (hfg : ContDiffAt ℝ (n + 1 : ℕ) f (g x)) (hfh : ContDiffAt ℝ (n + 1 : ℕ) f (h x)) :
    fderiv ℝ (fun u => f (g u) - f (h u)) =ᶠ[nhds x]
      fun u => (fderiv ℝ f (g u) - fderiv ℝ f (h u)).comp (fderiv ℝ g u) +
        (fderiv ℝ f (h u)).comp (fderiv ℝ (g - h) u) := by
  have hg' := hg.eventually (by simp)
  have hh' := hh.eventually (by simp)
  have hfg' := hg.continuousAt.preimage_mem_nhds (hfg.eventually (by simp))
  have hfh' := hh.continuousAt.preimage_mem_nhds (hfh.eventually (by simp))
  filter_upwards [hg', hh', hfg', hfh'] with u gu hu fgu fhu
  have gd := gu.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
  have hd := hu.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
  change ContDiffAt ℝ (n + 1 : ℕ) f (g u) at fgu
  change ContDiffAt ℝ (n + 1 : ℕ) f (h u) at fhu
  have fgd := fgu.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
  have fhd := fhu.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
  change fderiv ℝ ((f ∘ g) - (f ∘ h)) u = _
  rw [fderiv_sub (fgd.comp u gd) (fhd.comp u hd), fderiv_comp u fgd gd,
    fderiv_comp u fhd hd, fderiv_sub gd hd, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub]
  abel

private theorem smoothDerivativeAt {k n : ℕ} {f : V → W} {x : V}
    (hf : ContDiffAt ℝ n f x) (hkn : k + 1 ≤ n) : ContDiffAt ℝ k (fderiv ℝ f) x :=
  hf.fderiv_right (by exact_mod_cast hkn)

private theorem normDifferenceAux (n : ℕ) :
    ∀ {U : Type u} {V : Type v} {W : Type (max v w)} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      (f : V → W) (g h : U → V) (x : U) (M R δ : ℝ),
      0 ≤ M → 1 ≤ R → 0 ≤ δ →
      ContDiffAt ℝ n g x → ContDiffAt ℝ n h x →
      (∀ z ∈ segment ℝ (h x) (g x), ContDiffAt ℝ (n + 1 : ℕ) f z ∧
        ∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i f z‖ ≤ M) →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ R ∧
        ‖iteratedFDeriv ℝ i h x‖ ≤ R) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i (g - h) x‖ ≤ δ) →
      ‖iteratedFDeriv ℝ n (fun u => f (g u) - f (h u)) x‖ ≤
        differenceConstant n * M * R ^ n * δ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U V W _ _ _ _ _ _ f g h x M R δ hM hR hδ hg hh hf hinner hδ'
    cases n with
    | zero =>
      simp only [differenceConstant, one_mul, pow_zero, mul_one, norm_iteratedFDeriv_zero]
      refine (convex_segment (h x) (g x)).norm_image_sub_le_of_norm_fderiv_le (C := M)
        (fun z hz => (hf z hz).1.differentiableAt (by simp)) (fun z hz => ?_)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) |>.trans ?_
      · rw [← norm_iteratedFDeriv_one]
        exact (hf z hz).2 1 le_rfl
      · apply mul_le_mul_of_nonneg_left _ hM
        have h := hδ' 0 le_rfl
        rwa [norm_iteratedFDeriv_zero] at h
    | succ n =>
      have hfg := (hf (g x) (right_mem_segment ℝ _ _)).1
      have hfh := (hf (h x) (left_mem_segment ℝ _ _)).1
      let B := ContinuousLinearMap.compL ℝ U V W
      let F := fderiv ℝ f
      let G := fderiv ℝ g
      let H := fderiv ℝ (g - h)
      let P := fun u => B (F (g u) - F (h u)) (G u)
      let Q := fun u => B (F (h u)) (H u)
      have hkn : (n : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
      have hdFf := (smoothDerivativeAt hfg (k := n) (by omega)).comp x (hg.of_le hkn)
      have hdFh := (smoothDerivativeAt hfh (k := n) (by omega)).comp x (hh.of_le hkn)
      have hdFdiff : ContDiffAt ℝ n (fun u => F (g u) - F (h u)) x := hdFf.sub hdFh
      have hdG : ContDiffAt ℝ n G x := smoothDerivativeAt hg le_rfl
      have hdH : ContDiffAt ℝ n H x := smoothDerivativeAt (hg.sub hh) le_rfl
      have hP : ContDiffAt ℝ n P x := hdFdiff.clm_comp hdG
      have hQ : ContDiffAt ℝ n Q x := hdFh.clm_comp hdH
      have hE : fderiv ℝ (fun u => f (g u) - f (h u)) =ᶠ[nhds x] P + Q :=
        eventuallyDerivativeDifference hg hh
          (hfg.of_le (by exact_mod_cast Nat.le_succ (n + 1)))
          (hfh.of_le (by exact_mod_cast Nat.le_succ (n + 1)))
      rw [← norm_iteratedFDeriv_fderiv, (hE.iteratedFDeriv ℝ n).eq_of_nhds,
        iteratedFDeriv_add_apply hP hQ]
      refine (norm_add_le _ _).trans ?_
      have hB := ContinuousLinearMap.norm_compL_le (𝕜 := ℝ) (E := U) (Fₗ := V) (Gₗ := W)
      have hF : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun u => F (g u) - F (h u)) x‖ ≤
          differenceConstant i * M * R ^ i * δ := by
        intro i hi
        exact ih i (by omega) F g h x M R δ hM hR hδ
          (hg.of_le (by exact_mod_cast hi.trans (Nat.le_succ n)))
          (hh.of_le (by exact_mod_cast hi.trans (Nat.le_succ n)))
          (fun z hz => ⟨smoothDerivativeAt (hf z hz).1 (by omega),
            fun k hk => by
              change ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ ≤ M
              rw [norm_iteratedFDeriv_fderiv]
              exact (hf z hz).2 _ (by omega)⟩)
          (fun k hk hki => hinner k hk (by omega)) (fun k hk => hδ' k (by omega))
      have hFG : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (F ∘ h) x‖ ≤ i.factorial * M * R ^ i := by
        intro i hi
        refine normCompAt (hh.of_le (by exact_mod_cast hi.trans (Nat.le_succ n)))
          (smoothDerivativeAt hfh (by omega))
          (fun k hk => ?_) (fun k hk hki => ?_)
        · change ‖iteratedFDeriv ℝ k (fderiv ℝ f) (h x)‖ ≤ M
          rw [norm_iteratedFDeriv_fderiv]
          exact (hf (h x) (left_mem_segment ℝ _ _)).2 _ (by omega)
        · exact (hinner k hk (by omega)).2.trans (le_self_pow₀ hR (by omega))
      have hG : ∀ i ≤ n, ‖iteratedFDeriv ℝ i G x‖ ≤ R := by
        intro i hi
        change ‖iteratedFDeriv ℝ i (fderiv ℝ g) x‖ ≤ R
        rw [norm_iteratedFDeriv_fderiv]
        exact (hinner (i + 1) (by omega) (by omega)).1
      have hH : ∀ i ≤ n, ‖iteratedFDeriv ℝ i H x‖ ≤ δ := by
        intro i hi
        change ‖iteratedFDeriv ℝ i (fderiv ℝ (g - h)) x‖ ≤ δ
        rw [norm_iteratedFDeriv_fderiv]
        exact hδ' _ (by omega)
      have hPb := normBilinearAt B hdFdiff hdG
      have hQb := normBilinearAt B hdFh hdH
      calc
        _ ≤ (∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * (differenceConstant i * M * R ^ i * δ) * R) +
            ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (i.factorial * M * R ^ i) * δ := by
          apply add_le_add
          · refine hPb.trans ((mul_le_of_le_one_left (by positivity) hB).trans ?_)
            refine Finset.sum_le_sum fun i hi => ?_
            have hf' := hF i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
            have hg' := hG (n - i) (Nat.sub_le ..)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hf' (by positivity)) hg'
              (norm_nonneg _) (by have := differenceConstant_pos i; positivity)
          · refine hQb.trans ((mul_le_of_le_one_left (by positivity) hB).trans ?_)
            refine Finset.sum_le_sum fun i hi => ?_
            have hf' := hFG i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
            have hh' := hH (n - i) (Nat.sub_le ..)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hf' (by positivity)) hh'
              (norm_nonneg _) (by positivity)
        _ ≤ (∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * (differenceConstant i + i.factorial)) * M * R ^ (n + 1) * δ := by
          rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi => ?_
          have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hp := pow_le_pow_right₀ hR hin
          have hp' := pow_le_pow_right₀ hR (hin.trans (Nat.le_succ n))
          rw [pow_succ R n]
          calc
            _ ≤ (n.choose i : ℝ) * (differenceConstant i * M * R ^ n * δ) * R +
                (n.choose i : ℝ) * (i.factorial * M * R ^ (n + 1)) * δ := by
              have := differenceConstant_pos i
              gcongr
            _ = _ := by rw [pow_succ R n]; ring
        _ ≤ _ := by
          rw [differenceConstant, ← Fin.sum_univ_eq_sum_range (fun i =>
            (n.choose i : ℝ) * (differenceConstant i + i.factorial))]
          gcongr
          linarith

private noncomputable def differenceOrderBound (r : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (r + 1), differenceConstant i

private theorem differenceOrderBound_pos (r : ℕ) : 0 < differenceOrderBound r :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (differenceConstant_pos i).le)

private theorem differenceConstant_le {i r : ℕ} (hi : i ≤ r) :
    differenceConstant i ≤ differenceOrderBound r := by
  have h := Finset.single_le_sum (s := Finset.range (r + 1))
    (fun i _ => (differenceConstant_pos i).le) (Finset.mem_range.mpr (by omega : i < r + 1))
  unfold differenceOrderBound
  linarith

private theorem jetNormCompDifference_main : JetNormCompDifference.Stmt.{u,v,w} := by
  intro r
  have hC := differenceOrderBound_pos r
  refine ⟨(r + 1) * differenceOrderBound r * (r + 1).factorial *
    (r.factorial : ℝ) ^ r * r.factorial, by positivity, ?_⟩
  intro U V W _ _ _ _ _ _ _ f g h x M hg hh hf A
  let e : W ≃ₗᵢ[ℝ] ULift.{v} W := (LinearIsometryEquiv.ulift ℝ W).symm
  let F := e ∘ f
  let R := (r.factorial : ℝ) * A
  let δ := (r.factorial : ℝ) * jetNorm r (g - h) x
  have hM : 0 ≤ M := (Finset.sum_nonneg (fun _ _ => by positivity) :
    0 ≤ jetNorm (r + 1) f (g x)).trans (hf _ (left_mem_segment ℝ _ _)).2
  have hA : 1 ≤ A := by
    dsimp [A]
    have h1 : 0 ≤ jetNorm r (fun u => g u - g x) x :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ jetNorm r (fun u => h u - h x) x :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos r) hA
  have hδ : 0 ≤ δ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hinner (j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) :
      ‖iteratedFDeriv ℝ j g x‖ ≤ R ∧ ‖iteratedFDeriv ℝ j h x‖ ≤ R := by
    have hgj := hg.of_le (by exact_mod_cast hjr : (j : WithTop ℕ∞) ≤ r)
    have hhj := hh.of_le (by exact_mod_cast hjr : (j : WithTop ℕ∞) ≤ r)
    have hn : j ≠ 0 := by omega
    constructor
    · rw [← derivativeSubConstant hn hgj (g x)]
      refine (derivativeLeJet hjr _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : 0 ≤ jetNorm r (fun u => h u - h x) x :=
        Finset.sum_nonneg fun _ _ => by positivity
      dsimp [A]
      linarith
    · rw [← derivativeSubConstant hn hhj (h x)]
      refine (derivativeLeJet hjr _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : 0 ≤ jetNorm r (fun u => g u - g x) x :=
        Finset.sum_nonneg fun _ _ => by positivity
      dsimp [A]
      linarith
  have hDer (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (fun u => f (g u) - f (h u)) x‖ ≤
        differenceOrderBound r * ((r + 1).factorial * M) * R ^ r * δ := by
    have hf' (z : V) (hz : z ∈ segment ℝ (h x) (g x)) :
        ContDiffAt ℝ (j + 1 : ℕ) F z ∧
          ∀ i ≤ j + 1, ‖iteratedFDeriv ℝ i F z‖ ≤ (r + 1).factorial * M := by
      rw [segment_symm] at hz
      refine ⟨e.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
        ((hf z hz).1.of_le (by exact_mod_cast Nat.succ_le_succ hj)), fun i hi => ?_⟩
      rw [e.norm_iteratedFDeriv_comp_left f z]
      exact (derivativeLeJet (hi.trans (Nat.succ_le_succ hj)) f z).trans
        (mul_le_mul_of_nonneg_left (hf z hz).2 (by positivity))
    have hbound := normDifferenceAux.{u,v,w} j F g h x ((r + 1).factorial * M) R δ
      (by positivity) hR hδ (hg.of_le (by exact_mod_cast hj)) (hh.of_le (by exact_mod_cast hj))
      hf' (fun i hi hij => hinner i hi (hij.trans hj))
      (fun i hi => derivativeLeJet (hi.trans hj) _ _)
    have he : (fun u => F (g u) - F (h u)) = e ∘ (fun u => f (g u) - f (h u)) := by
      funext u
      exact (map_sub e _ _).symm
    rw [he, e.norm_iteratedFDeriv_comp_left] at hbound
    exact hbound.trans (by gcongr; exact differenceConstant_le hj)
  refine (jetLeOfDerivatives (by positivity) hDer).trans_eq ?_
  change _ = _ * M * A ^ r * jetNorm r (g - h) x
  dsimp only [R, δ]
  rw [mul_pow]
  ring

theorem JetNormCompDifference.proof : JetNormCompDifference.Stmt := jetNormCompDifference_main

end SigmaModel.Bg
