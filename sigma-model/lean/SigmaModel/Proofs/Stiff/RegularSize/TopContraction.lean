module

public import SigmaModel.Proofs.Stiff.RegularSize.SpatialSums
public import SigmaModel.Proofs.Stiff.RegularSize.WardSubtraction

/-! # Summing the rotation-subtracted top derivative of RegularSizeEstimate
(P2:L2654–2666). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact

private theorem anchored_jet_sum {X : Type*} [Fintype X] [DecidableEq X] {d n : ℕ}
    (U : Config X d → ℝ) (q : Config X d) (x : X) (v : Amb d) (u : Fin n → X → Amb d) :
    iteratedFDeriv ℝ (n+1) (normalizedExtension U) (fun y => (q y : Amb d))
      (Fin.cons (Pi.single x v) u) =
      ∑ Z : Fin n → X, jet U q (Fin.cons x Z) (Fin.cons v (fun i => u i (Z i))) := by
  classical
  let H := iteratedFDeriv ℝ (n+1) (normalizedExtension U) (fun y => (q y : Amb d))
  let F := H.curryLeft (Pi.single x v)
  have he (i : Fin n) : (∑ y : X, Pi.single y (u i y)) = u i := by
    funext y
    simp [Finset.sum_apply]
  calc
    _ = F (fun i => ∑ y : X, Pi.single y (u i y)) := by
      simp only [he, F, H, ContinuousMultilinearMap.curryLeft_apply]
    _ = ∑ Z : Fin n → X, F (fun i => Pi.single (Z i) (u i (Z i))) :=
      F.map_sum (fun i y => Pi.single y (u i y))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro Z _
      unfold jet
      rw [ContinuousMultilinearMap.curryLeft_apply]
      congr 1
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- If the corrected fields in the remaining slots have the prediction difference
bound, their contraction against the top incoming derivative has the factor
`L²/L^n`, with n the number of corrected slots. -/
theorem corrected_top_contraction (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid), g.Legal → a / g.L ≤ c → ∀ (d : ℕ)
      (U : Config g.X d → ℝ) (q : Config g.X d) (I : Fin (n+1) → g.Y)
      (v : g.X → Amb d) (w : g.X → Fin n → g.X → Amb d)
      (A M : ℝ), 0 ≤ A → 0 ≤ M →
      (∀ (Z : Fin (n+1) → g.X) (u : Fin (n+1) → Amb d), (∀ i, ‖u i‖ ≤ 1) →
        |jet U q Z u| ≤ M * Real.exp (-(2 * (n : ℝ) * c) * diameter Z)) →
      (∀ x, ‖v x‖ ≤ A * Real.exp (-a * siteDist (g.index x) (I 0))) →
      (∀ x i y, ‖w x i y‖ ≤ A * ((siteDist x y : ℝ) / g.L) *
        Real.exp (a * siteDist x y / g.L - a * siteDist (g.index x) (I i.succ))) →
      (∑ x : g.X, |iteratedFDeriv ℝ (n+1) (normalizedExtension U)
        (fun y => (q y : Amb d)) (Fin.cons (Pi.single x (v x)) (w x))|) ≤
        C * (M * A^(n+1)) * ((g.L : ℝ)^2 / (g.L : ℝ)^n) *
          Real.exp (-(a/4) * diameter I) := by
  obtain ⟨C, hC, hsum⟩ := highest_order_weight_sum n ha hc
  refine ⟨C, hC, ?_⟩
  intro g hg hscale d U q I v w A M hA hM hjet hv hw
  have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  classical
  let F (x : g.X) (Z : Fin n → g.X) :=
    Real.exp (-a * ∑ i, (siteDist (g.index x) (I i) : ℝ)) *
      (Real.exp (-(2 * (n : ℝ) * c) * diameter (Fin.cons x Z) +
        ∑ i, a/g.L * (siteDist x (Z i) : ℝ)) *
        ∏ i, (siteDist x (Z i) : ℝ)) / (g.L : ℝ)^n
  have hb (x : g.X) (Z : Fin n → g.X) :
      |jet U q (Fin.cons x Z) (Fin.cons (v x) (fun i => w x i (Z i)))| ≤
        (M * A^(n+1)) * F x Z := by
    refine (abs_jet_le_mul_prod (hjet (Fin.cons x Z)) _).trans ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hp : (∏ i, ‖w x i (Z i)‖) ≤
        ∏ i, A * ((siteDist x (Z i) : ℝ) / g.L) *
          Real.exp (a * siteDist x (Z i) / g.L - a * siteDist (g.index x) (I i.succ)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hw x i (Z i))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (hv x) hp (by positivity) (by positivity)) (by positivity)).trans_eq ?_
    simp only [F, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_div_distrib, ← Real.exp_sum, Fin.sum_univ_succ]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have he₁ :
        Real.exp (a * (∑ i, (siteDist x (Z i) : ℝ)) / g.L -
          a * (∑ i : Fin n, (siteDist (g.index x) (I i.succ) : ℝ))) =
          Real.exp (a/g.L * (∑ i, (siteDist x (Z i) : ℝ))) *
          Real.exp (-a * (∑ i : Fin n, (siteDist (g.index x) (I i.succ) : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [← Finset.sum_div, ← Finset.mul_sum, he₁]
    simp only [mul_add, Real.exp_add]
    ring_nf
  calc
    _ ≤ ∑ x, ∑ Z, (M * A^(n+1)) * F x Z := by
      apply Finset.sum_le_sum
      intro x _
      rw [anchored_jet_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Z _ => hb x Z)
    _ = (M * A^(n+1)) * ∑ x, ∑ Z, F x Z := by simp only [Finset.mul_sum]
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_left (hsum g hg hscale I) (by positivity : 0 ≤ M*A^(n+1))
      refine hs.trans_eq ?_
      ring

/-- Sum an anchored derivative whose other slots are allowed to grow slowly away from the anchor.
This is used for the lower jets left by the rotation identity. -/
theorem anchored_lower_contraction (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid), g.Legal → ∀ (d m : ℕ)
      (U : Config g.X d → ℝ) (q : Config g.X d) (I : Fin (m+1) → g.Y)
      (v : g.X → Amb d) (w : g.X → Fin n → g.X → Amb d)
      (f : g.X → ℝ) (b : g.X → Fin n → ℝ) (A M t : ℝ),
      0 ≤ A → 0 ≤ M → 0 ≤ t → (n : ℝ)*t ≤ c/2 →
      (∀ x, 0 ≤ f x) → (∀ x i, 0 ≤ b x i) →
      (∀ (Z : Fin (n+1) → g.X) (u : Fin (n+1) → Amb d), (∀ i, ‖u i‖ ≤ 1) →
        |jet U q Z u| ≤ M * Real.exp (-c * diameter Z)) →
      (∀ x, ‖v x‖ ≤ f x) →
      (∀ x i y, ‖w x i y‖ ≤ b x i * Real.exp (t * siteDist x y)) →
      (∀ x, f x * ∏ i, b x i ≤
        A * Real.exp (-a * ∑ i, (siteDist (g.index x) (I i) : ℝ))) →
      (∑ x : g.X, |iteratedFDeriv ℝ (n+1) (normalizedExtension U)
        (fun y => (q y : Amb d)) (Fin.cons (Pi.single x (v x)) (w x))|) ≤
        C * (M * A) * (g.L : ℝ)^2 * Real.exp (-(a/4) * diameter I) := by
  let r := c/(2*((n : ℝ)+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrn : r*(n : ℝ) ≤ c/2 := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*((n : ℝ)+1))]
    nlinarith
  obtain ⟨C₁, hC₁, hs₁⟩ := CompactQuartic.exp_mass hr
  obtain ⟨C₂, hC₂, hs₂⟩ := coarse_anchor_mass ha
  refine ⟨(C₁+1)^n*C₂, by positivity, ?_⟩
  intro g hg d m U q I v w f b A M t hA hM ht htn hf hb hj hv hw hprod
  classical
  let u (x y : g.X) := Real.exp (-r * siteDist x y)
  have hrow (x : g.X) : (∑ y, u x y) ≤ C₁+1 := (hs₁ g.fine x).trans (by linarith)
  let E (x : g.X) := Real.exp (-a * ∑ i, (siteDist (g.index x) (I i) : ℝ))
  have hterm (x : g.X) (Z : Fin n → g.X) :
      |jet U q (Fin.cons x Z) (Fin.cons (v x) fun i => w x i (Z i))| ≤
        M * A * E x * ∏ i, u x (Z i) := by
    refine (abs_jet_le_mul_prod (hj (Fin.cons x Z)) _).trans ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hb' (i : Fin n) : ‖w x i (Z i)‖ ≤ b x i * Real.exp (t * siteDist x (Z i)) :=
      hw x i (Z i)
    have hp := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => norm_nonneg (w x i (Z i))) (fun i _ => hb' i)
    let D : ℝ := diameter (Fin.cons x Z)
    let F := ∑ i, (siteDist x (Z i) : ℝ)
    have hF : F ≤ (n : ℝ) * D := by
      have hh (i : Fin n) : (siteDist x (Z i) : ℝ) ≤ D := by
        have h := CompactQuartic.dist_le_diameter (Fin.cons x Z) 0 i.succ
        dsimp only [D]
        exact_mod_cast (show siteDist x (Z i) ≤ diameter (Fin.cons x Z) by simpa using h)
      simpa only [F, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hh i)
    have hexp : -c * D + t * F ≤ -r * F := by
      have h₁ := mul_le_mul_of_nonneg_left hF ht
      have h₂ := mul_le_mul_of_nonneg_left hF hr.le
      have h₃ := mul_le_mul_of_nonneg_right htn (Nat.cast_nonneg _ : 0 ≤ D)
      have h₄ := mul_le_mul_of_nonneg_right hrn (Nat.cast_nonneg _ : 0 ≤ D)
      linarith
    calc
      _ ≤ (M * Real.exp (-c * D)) *
          (f x * ∏ i, b x i * Real.exp (t * siteDist x (Z i))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hv x) hp (by positivity) (hf x))
          (by positivity)
      _ = M * (f x * ∏ i, b x i) * Real.exp (-c * D + t * F) := by
        simp only [F, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_add]
        ring
      _ ≤ M * (A * E x) * Real.exp (-r * F) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hprod x) hM)
          (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by dsimp [E]; positivity)
      _ = M * A * E x * ∏ i, u x (Z i) := by
        simp only [u, F, ← Real.exp_sum, ← Finset.mul_sum, mul_assoc]
  calc
    _ ≤ ∑ x : g.X, ∑ Z : Fin n → g.X, M * A * E x * ∏ i, u x (Z i) := by
      apply Finset.sum_le_sum
      intro x _
      rw [anchored_jet_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Z _ => hterm x Z)
    _ ≤ ∑ x, M * A * E x * (C₁+1)^n := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have hn : 0 ≤ ∑ y, u x y := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
      have hp : (∏ _i : Fin n, ∑ y, u x y) ≤ ∏ _i : Fin n, (C₁+1) :=
        Finset.prod_le_prod₀ (fun _ _ => hn) (fun _ _ => hrow x)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        mul_le_mul_of_nonneg_left hp (show 0 ≤ M*A*E x by dsimp [E]; positivity)
    _ = (M*A*(C₁+1)^n) * ∑ x, E x := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left (hs₂ g hg I)
        (by positivity : 0 ≤ M*A*(C₁+1)^n)).trans_eq (by ring)


end SigmaModel.RegularSizeEstimate

