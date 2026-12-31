module

public import SigmaModel.Proofs.Step.Away.Boost
public import SigmaModel.Proofs.Step.Away.MatrixZero
public import SigmaModel.Proofs.Step.Away.PolynomialUniform
public import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-! The complete family of strengthened kind estimates for LowAway (L2008–L2010). -/

public section

namespace SigmaModel.Away

open Classical ExpPolynomialTerms

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private noncomputable def cutKind (κ : TermKind) (w : G' → Finset G' → ℝ) :
    G' → Finset G' → ℝ := fun o P => if longLabel X (.term κ o P 0) then 0 else w o P

private theorem cut_kindBound {r : ℕ} {κ : TermKind} {w : G' → Finset G' → ℝ}
    (hw : X.KindBound r κ w)
    (hz : ∀ s o P, longLabel X (.term κ o P 0) → X.expo s κ o P = 0) :
    X.KindBound r κ (cutKind X κ w) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro o P
    unfold cutKind
    split_ifs
    · exact le_rfl
    · exact hw.nonneg o P
  · intro o P h
    apply hw.conn o P
    intro hz
    exact h (by simp [cutKind,hz])
  · intro s o P hB hg hs
    by_cases h : longLabel X (.term κ o P 0)
    · simp [cutKind,h,hz s o P h]
    · simpa [cutKind,h] using hw.value s o P hB hg hs
  · intro s o P hB hg hs hm
    by_cases h : longLabel X (.term κ o P 0)
    · have he : (fun V => X.expo {s with V := V} κ o P) = fun _ => 0 := by
        funext V
        exact hz _ o P h
      rw [he, cutKind, ite_eq_left h]
      simpa using (SquareNormal.jet_const (r := r) (u := X.u') (V := s.V) (0 : 𝕜))
    · simpa [cutKind,h] using hw.jet s o P hB hg hs hm

private theorem cut_site {κ : TermKind} {w : G' → Finset G' → ℝ} {t ρ : ℝ}
    (hw : ∀ o P, 0 ≤ w o P)
    (hboost : ∀ o P, kindBoost X κ o P = longBoost X (.term κ o P 0))
    (h : SiteLe X.T' X.M' t (fun p : G' × Finset G' => X.supp (.term κ p.1 p.2 0))
      (fun p => w p.1 p.2) ρ) :
    SiteLe X.T' X.M' t (fun p : G' × Finset G' => X.supp (.term κ p.1 p.2 0))
      (fun p => kindBoost X κ p.1 p.2 * cutKind X κ w p.1 p.2) ρ := by
  refine h.mono le_rfl (fun p => ?_) (fun p => hw p.1 p.2) le_rfl
  rw [hboost]
  unfold longBoost cutKind
  split_ifs
  · simpa using hw p.1 p.2
  · simp

/-- Regularity and the coarse geometry needed to cut the ordinary kinds. -/
structure KindGeometry : Prop where
  grid : X.g.IsLawful
  coarse : X.T.IsCoarse X.g X.T'
  side : (2000 : ℝ) ≤ X.g.side
  M' : (200 : ℝ) ≤ X.M'
  ratio : (X.M : ℝ) ≤ 2*X.M'
  prec : ∀ x y, X.range < X.T.dist x y → X.prec x y = 0
  symm : ∀ x y, X.T.dist x y = X.T.dist y x

/-- The complete set of envelopes for exponents, with one common bound proportional
to the second power of the noise scale after amplification of long labels. -/
@[expose] def BoostedKinds (r : ℕ) (t ρ : ℝ) : Prop :=
  ∀ κ : TermKind, ∃ w, X.KindBound r κ w ∧
    SiteLe X.T' X.M' t (fun p : G' × Finset G' => X.supp (.term κ p.1 p.2 0))
      (fun p => kindBoost X κ p.1 p.2 * w p.1 p.2) ρ

theorem boosted_kinds {r m : ℕ} {t K δ : ℝ} (hK : 1 ≤ K)
    (hX : X.toStepData.IsNormal) (hδ' : δ ≤ (X.b^2)⁻¹)
    (hg : KindGeometry X) (hk : X.HasKinds t 2 m K r δ)
    (hp : ∀ j : Fin 2, X.KindBound r (.poly j) (majorant X j) ∧
      SiteLe X.T' X.M' t (fun l : G' × Finset G' => X.supp (.term (.poly j) l.1 l.2 0))
        (fun l => longBoost X (.term (.poly j) l.1 l.2 0) * majorant X j l.1 l.2)
        (K*X.big^m*X.eps^(2*((j : ℕ)+1)))) :
    BoostedKinds X r t (K*X.big^m*X.eps^2) := by
  have he : 0 < X.eps := by
    unfold StepData.eps
    exact inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hX.strength))
  have he₁ : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hX.strength)
  have hE : X.eps^2 = X.b⁻¹ := by
    unfold StepData.eps
    rw [inv_pow, Real.sq_sqrt (by linarith [hX.strength])]
  have hδ₂ : δ ≤ X.eps^2 := by
    refine hδ'.trans ?_
    rw [← inv_pow, ← hE]
    exact pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ he.le he₁) (by decide)
  have hbig : 1 ≤ X.big^m := one_le_pow₀ hX.big
  have hB : 0 ≤ K*X.big^m := by positivity
  have hm (a : ℕ) (ha : 2 ≤ a) : K*X.big^m*X.eps^a ≤ K*X.big^m*X.eps^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le he₁ ha) hB
  intro κ
  obtain ⟨w,hw,hs⟩ := hk κ
  cases κ with
  | loc =>
    have hz s o P (hl : longLabel X (.term .loc o P 0)) : X.expo s .loc o P = 0 := by
      have hP : P ≠ ∅ := by
        intro h
        subst P
        exact loc_short X o 0 hg.side hg.M' hg.ratio hl
      simp [StepOn.expo,hP]
    exact ⟨cutKind X .loc w,cut_kindBound X hw hz,
      cut_site X hw.nonneg (fun _ _ => rfl) hs⟩
  | mat j =>
    by_cases hj : j.val < 2
    · have hz s o P (hl : longLabel X (.term (.mat j) o P 0)) :
          X.expo s (.mat j) o P = 0 := by
        change (X.matExp s j o P : 𝕜) = 0
        rw [mat_long_zero X hg.grid hg.coarse hg.side hg.M' hg.ratio hg.prec hg.symm
          s j hj o P hl]
        simp
      have hcut := cut_kindBound X hw hz
      refine ⟨cutKind X (.mat j) w,hcut,?_⟩
      exact (cut_site X hw.nonneg (fun _ _ => rfl) hs).mono le_rfl (fun _ => le_rfl)
        (fun p => mul_nonneg (zero_le_one.trans (kindBoost_ge_one X hX.strength _ _ _))
          (hcut.nonneg _ _)) (hm _ (by omega))
    · have hj' : j.val = 2 := by omega
      have hs' : SiteLe X.T' X.M' t
          (fun p : G' × Finset G' => X.supp (.term (.mat j) p.1 p.2 0))
          (fun p => kindBoost X (.mat j) p.1 p.2 * w p.1 p.2)
          (X.b^2*(K*X.big^m*X.eps^6)) := by
        intro y Y hy
        calc
          _ ≤ ∑ p ∈ Y, Real.exp (t*X.T'.load X.M' (X.supp (.term (.mat j) p.1 p.2 0))) *
              (X.b^2*w p.1 p.2) := by
            apply Finset.sum_le_sum
            intro p _
            apply mul_le_mul_of_nonneg_left
            · apply mul_le_mul_of_nonneg_right _ (hw.nonneg _ _)
              simp only [kindBoost,longBoost]
              split_ifs
              · exact le_rfl
              · exact one_le_pow₀ hX.strength
            · positivity
          _ = X.b^2 * ∑ p ∈ Y, Real.exp (t*X.T'.load X.M'
              (X.supp (.term (.mat j) p.1 p.2 0))) * w p.1 p.2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (by simpa [kindSize,hj'] using hs y Y hy) (sq_nonneg _)
      have heq : X.b^2*(K*X.big^m*X.eps^6) = K*X.big^m*X.eps^2 := by
        rw [show X.eps^6 = (X.eps^2)^3 by ring,hE]
        field_simp [show X.b ≠ 0 by linarith [hX.strength]]
      exact ⟨w,hw,heq ▸ hs'⟩
  | poly j =>
    obtain ⟨hw',hs'⟩ := hp j
    refine ⟨majorant X j,hw',?_⟩
    exact hs'.mono le_rfl (fun _ => le_rfl)
      (fun p => mul_nonneg (zero_le_one.trans (kindBoost_ge_one X hX.strength
        (.poly j) p.1 p.2)) (hw'.nonneg _ _)) (hm _ (by omega))
  | smooth =>
    exact ⟨w,hw,by
      simpa [kindBoost] using hs.mono le_rfl (fun _ => le_rfl) (fun p => hw.nonneg _ _)
        (mul_le_mul_of_nonneg_left hδ₂ hB)⟩
  | res | tail =>
    exact ⟨w,hw,by
      simpa [kindBoost] using hs.mono le_rfl (fun _ => le_rfl) (fun p => hw.nonneg _ _)
        (by
          simp only [kindSize]
          exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by linarith) hbig) (sq_nonneg _))⟩

end SigmaModel.Away
