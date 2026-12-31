module

public import SigmaModel.Proofs.Stiff.RegularSize.TopContraction
import SigmaModel.Proofs.Stiff.JetStep.Symmetric

/-! # Local lower-order terms from rotation subtraction (P2:L2654–2659) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact

/-- The anchor in a lower-order derivative can occupy any slot. -/
theorem anchored_slot_contraction (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid), g.Legal → ∀ (d m : ℕ)
      (U : Config g.X d → ℝ) (q : Config g.X d) (I : Fin (m+1) → g.Y)
      (_hU : ContDiffAt ℝ (n+1 : ℕ) (normalizedExtension U) (fun y => (q y : Amb d)))
      (v : g.X → Fin (n+1) → g.X → Amb d) (j : Fin (n+1))
      (b : g.X → Fin (n+1) → ℝ) (A M t : ℝ),
      0 ≤ A → 0 ≤ M → 0 ≤ t → (n : ℝ)*t ≤ c/2 →
      (∀ x i, 0 ≤ b x i) →
      (∀ (Z : Fin (n+1) → g.X) (u : Fin (n+1) → Amb d), (∀ i, ‖u i‖ ≤ 1) →
        |jet U q Z u| ≤ M * Real.exp (-c * diameter Z)) →
      (∀ x, v x j = Pi.single x (v x j x)) →
      (∀ x i y, ‖v x i y‖ ≤ b x i * Real.exp (t * siteDist x y)) →
      (∀ x, ∏ i, b x i ≤ A * Real.exp (-a * ∑ i, (siteDist (g.index x) (I i) : ℝ))) →
      (∑ x : g.X, |iteratedFDeriv ℝ (n+1) (normalizedExtension U)
        (fun y => (q y : Amb d)) (v x)|) ≤
        C * (M * A) * (g.L : ℝ)^2 * Real.exp (-(a/4) * diameter I) := by
  obtain ⟨C, hC, hsum⟩ := anchored_lower_contraction n ha hc
  refine ⟨C, hC, ?_⟩
  intro g hg d m U q I hU v j b A M t hA hM ht ht' hb hj hanchor hv hprod
  let σ : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 j
  have hσ : σ 0 = j := Equiv.swap_apply_left 0 j
  have he (x : g.X) : v x ∘ σ =
      Fin.cons (Pi.single x (v x j x)) (fun i => v x (σ i.succ)) := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    rw [Function.comp_apply, hσ, Fin.cons_zero]
    exact hanchor x
  have hv' (x : g.X) : ‖v x j x‖ ≤ b x (σ 0) := by
    have hs : siteDist x x = 0 := by simp [siteDist]
    simpa only [hσ, hs, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using hv x j x
  have hprod' (x : g.X) : b x (σ 0) * ∏ i : Fin n, b x (σ i.succ) ≤
      A * Real.exp (-a * ∑ i, (siteDist (g.index x) (I i) : ℝ)) := by
    rw [← Fin.prod_univ_succ (f := fun i => b x (σ i)), Equiv.prod_comp σ (b x)]
    exact hprod x
  have h := hsum g hg d m U q I (fun x => v x j x) (fun x i => v x (σ i.succ))
    (fun x => b x (σ 0)) (fun x i => b x (σ i.succ)) A M t hA hM ht ht'
    (fun x => hb x _) (fun x i => hb x _) hj hv' (fun x i y => hv x _ y) hprod'
  simpa only [← he, ReferenceJetStep.iteratedFDeriv_perm hU] using h

private theorem single_map {g : Grid} {d : ℕ} (x : g.X) (u : Amb d)
    (A : Amb d →L[ℝ] Amb d) : A ∘ Pi.single x u = Pi.single x (A u) := by
  funext y
  simp only [Function.comp_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The sum of the Ward correction terms is bounded using jets of one lower order. -/
theorem ward_correction_bound (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid), g.Legal → ∀ (d : ℕ) {τ : ℝ}
      (U : Config g.X d → ℝ) (q : Config g.X d) (I : Fin (n+2) → g.Y)
      (_hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart τ))),
      (∀ r q, q ∈ chart τ → U (rotConfig r q) = U q) → q ∈ chart τ →
      ∀ (u : g.X → Fin (n+2) → g.X → Amb d)
        (A : g.X → Fin (n+2) → Amb d →L[ℝ] Amb d) (B M t : ℝ),
      0 ≤ B → 0 ≤ M → 0 ≤ t → (n : ℝ)*t ≤ c/2 →
      (∀ x, u x 0 = Pi.single x (u x 0 x)) → (∀ x, A x 0 = 0) →
      (∀ x i, Bg.SpinSkew (A x i)) →
      (∀ (Z : Fin (n+1) → g.X) (v : Fin (n+1) → Amb d), (∀ i, ‖v i‖ ≤ 1) →
        |jet U q Z v| ≤ M * Real.exp (-c * diameter Z)) →
      (∀ x i, ‖A x i‖ ≤ B * Real.exp (-a * siteDist (g.index x) (I i))) →
      (∀ x i y, ‖u x i y‖ ≤ B * Real.exp (-a * siteDist (g.index x) (I i)) *
        Real.exp (t * siteDist x y)) →
      let L (_x : g.X) := iteratedFDeriv ℝ (n+2) (normalizedExtension U)
        (fun y => (q y : Amb d))
      (∑ x, |L x (u x) - L x (fun i => u x i - A x i ∘ (fun y => (q y : Amb d)))|) ≤
        C * M * B^(n+2) * (g.L : ℝ)^2 * Real.exp (-(a/4) * diameter I) := by
  obtain ⟨C, hC, hsum⟩ := anchored_slot_contraction n ha hc
  refine ⟨(n+2 : ℝ)*(n+1 : ℝ)*C*2^(n+1), by positivity, ?_⟩
  intro g hg d τ U q I hU hrot hq u A B M t hB hM ht ht' hu hA₀ hA hjet hAloc huloc L
  classical
  let e (x : g.X) (i : Fin (n+2)) := Real.exp (-a * siteDist (g.index x) (I i))
  let T (x : g.X) (y : g.X) := Real.exp (t * siteDist x y)
  have hT (x y : g.X) : 1 ≤ T x y := Real.one_le_exp_iff.mpr (by positivity)
  let qv : g.X → Amb d := fun y => q y
  let w (x : g.X) (i : Fin (n+2)) (j : Fin (n+2)) :=
    if j.val < i.val then u x j - A x j ∘ qv else u x j
  let v (x : g.X) (i : Fin (n+2)) := w x i ∘ i.succAbove
  let D (x : g.X) (i : Fin (n+2)) (j : Fin (n+1)) : Fin (n+1) → g.X → Amb d :=
    Fin.snoc (v x i ∘ j.succAbove) (A x i ∘ v x i j)
  let H := iteratedFDeriv ℝ (n+1) (normalizedExtension U) qv
  have hHs : ContDiffAt ℝ (n+1 : ℕ) (normalizedExtension U) qv :=
    (CompactQuartic.smooth_at_config hU hq).of_le (by simp)
  have heq (x : g.X) : L x (u x) -
      L x (fun i => u x i - A x i ∘ qv) = -∑ i, ∑ j, H (D x i j) := by
    have h := subtract_rotation_fields hU hrot hq (u x) (A x) (hA x)
    change L x (u x) = L x (fun i => u x i - A x i ∘ qv) - ∑ i, ∑ j, H (D x i j) at h
    linarith
  have hw (x : g.X) (i j : Fin (n+2)) (y : g.X) :
      ‖w x i j y‖ ≤ (2*B) * e x j * T x y := by
    have hqv : ‖qv y‖ = 1 := by simp [qv]
    have h := (A x j).le_opNorm (qv y)
    rw [hqv, mul_one] at h
    have h' := (h.trans (hAloc x j)).trans
      (le_mul_of_one_le_right (by dsimp [e]; positivity : 0 ≤ B * e x j) (hT x y))
    dsimp only [w]
    split
    · exact ((norm_sub_le _ _).trans (add_le_add (huloc x j y) h')).trans_eq (by ring)
    · exact (huloc x j y).trans (by
        gcongr
        linarith)
  have hD (i : Fin (n+2)) (j : Fin (n+1)) :
      (∑ x, |H (D x i j)|) ≤
        C * (M * ((2*B)^(n+1)*B)) * (g.L : ℝ)^2 * Real.exp (-(a/4) * diameter I) := by
    by_cases hi : i = 0
    · subst i
      have hz (x : g.X) : H (D x 0 j) = 0 := by
        apply ContinuousMultilinearMap.map_coord_zero _ (Fin.last n)
        simp [D, hA₀]
      simp only [hz, abs_zero, Finset.sum_const_zero]
      positivity
    let b (x : g.X) : Fin (n+1) → ℝ :=
      Fin.snoc (fun k => (2*B) * e x (i.succAbove (j.succAbove k)))
        (B * e x i * ((2*B) * e x (i.succAbove j)))
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    have hvk (x : g.X) : v x i k = Pi.single x (v x i k x) := by
      simp only [v, Function.comp_apply, hk]
      have hw0 : w x i 0 = u x 0 := by
        unfold w
        split <;> simp [hA₀]
      rw [hw0]
      exact hu x
    have hsupp : ∃ l, ∀ x, D x i j l = Pi.single x (D x i j l x) := by
      by_cases hkj : k = j
      · subst k
        refine ⟨Fin.last n, fun x => ?_⟩
        simp only [D, Fin.snoc_last]
        conv_lhs => rw [hvk x]
        simp only [single_map, Function.comp_apply]
      · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hkj
        exact ⟨l.castSucc, fun x => by
          simpa only [D, Fin.snoc_castSucc, Function.comp_apply, hl] using hvk x⟩
    obtain ⟨j₀, hj₀⟩ := hsupp
    refine hsum g hg d (n+1) U q I hHs (fun x => D x i j) j₀ b
      ((2*B)^(n+1)*B) M t (by positivity) hM ht ht' ?_ hjet hj₀ ?_ ?_
    · intro x l
      refine Fin.lastCases ?_ (fun k => ?_) l
      · simp only [b, Fin.snoc_last]
        dsimp [e]
        positivity
      · simp only [b, Fin.snoc_castSucc]
        dsimp [e]
        positivity
    · intro x l y
      refine Fin.lastCases ?_ (fun k => ?_) l
      · simp only [b, D, Fin.snoc_last, Function.comp_apply]
        exact ((A x i).le_opNorm _).trans ((mul_le_mul (hAloc x i) (hw x i _ y)
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
      · simp only [b, D, Fin.snoc_castSucc, Function.comp_apply]
        exact hw x i _ y
    · intro x
      rw [Fin.prod_univ_castSucc, show
        (∏ l : Fin n, b x l.castSucc) = ∏ l : Fin n, (2*B)*e x (i.succAbove (j.succAbove l))
          from Finset.prod_congr rfl fun l _ => Fin.snoc_castSucc _ _ l]
      simp only [b, Fin.snoc_last, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have he' : (∏ l : Fin (n+2), e x l) = e x i * (e x (i.succAbove j) *
          ∏ l : Fin n, e x (i.succAbove (j.succAbove l))) := by
        rw [Fin.prod_univ_succAbove _ i]
        congr 1
        exact Fin.prod_univ_succAbove (fun l => e x (i.succAbove l)) j
      rw [Finset.mul_sum, Real.exp_sum]
      change _ ≤ _ * ∏ l : Fin (n+2), e x l
      rw [he', pow_succ]
      exact le_of_eq (by ring)
  calc
    _ = ∑ x, |∑ i, ∑ j, H (D x i j)| := by
      apply Finset.sum_congr rfl
      intro x _
      rw [heq, abs_neg]
    _ ≤ ∑ x, ∑ i, ∑ j, |H (D x i j)| := by
      exact Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∑ j, ∑ x, |H (D x i j)| := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ _ := by
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hD i j).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat, mul_pow]
      ring

end SigmaModel.RegularSizeEstimate
