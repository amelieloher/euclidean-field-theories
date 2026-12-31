module

public import SigmaModel.Proofs.Step.Nominal.GroupingBase
public import SigmaModel.Proofs.Step.NominalFold.FamilyBounds
public import SigmaModel.Proofs.Step.RawAway.Bounds

/-! Grouping absolutely bounded graph terms, including away terms (L2086–L2092). -/

public section

namespace SigmaModel.Nominal

open Classical Tools

variable {𝕜 G I : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
    {T : Periods G} {u s B : ℝ}

/-- Absolute boundedness, locality and invariance pass from individual graph terms
to a grouped family. -/
theorem grouped_tested (hu : 0 < u) (hs : 0 ≤ s)
    (key : G → I → Finset G × Finset (EdgeOf G))
    (f : G → I → Config G n → 𝕜) (N : G → I → ℝ)
    (hN : ∀ o i, 0 ≤ N o i)
    (hB : ∀ o (S : Finset I),
      ∑ i ∈ S, Real.exp (s * T.load M (key o i).1) * N o i ≤ B)
    (hk : ∀ o i, o ∈ T.sites (key o i).2 ∧ T.sites (key o i).2 ⊆ (key o i).1 ∧
      T.Connected (key o i).1)
    (hl : ∀ o i, DependsOn (f o i) (T.sites (key o i).2 : Set G))
    (hi : ∀ o i (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, f o i (rotConfig g q) = f o i q)
    (hd : ∀ o i q, (∀ e ∈ (key o i).2, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n), ContDiffAt ℝ r (fun z => f o i (rotateSpins A z q)) 0)
    (hj : ∀ o i, T.JetLe r u o (key o i).2 (f o i) (N o i)) :
    (groupedTerms key f).IsLocal T r u ∧ (groupedTerms key f).NormLe T r M u s B := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, grouped_normLe hu hs key f N hN hB hl hd hj⟩
  · intro o P E h
    by_contra hn
    apply h
    funext q
    unfold groupedTerms
    have he (i : I) : key o i ≠ (P, E) := fun hi => hn (by simpa [hi] using hk o i)
    simp [he]
  · intro o P E q q' hq
    apply tsum_congr
    intro i
    by_cases he : key o i = (P,E)
    · simpa only [he, ite_true] using hl o i (by simpa only [he] using hq)
    · simp [he]
  · intro o P E g q
    unfold groupedTerms
    simp only [hi]
  · intro o P E q hq m A
    let a (i : I) := if key o i = (P, E) then N o i else 0
    let p (i : I) (V : Config G n) := if key o i = (P,E) then f o i V else 0
    have ha : Summable a := ((grouped_budget hs key N hN hB o).1).of_nonneg_of_le
      (fun i => by unfold a; split_ifs; exacts [hN o i, le_rfl])
      (fun i => by unfold a; split_ifs; exacts [le_rfl, hN o i])
    apply jetLe_tsum_smooth hu ha (f := p) (b := a) (o := o)
    · intro i
      by_cases he : key o i = (P,E)
      · simpa [p, he] using hl o i
      · simp only [p, he, ite_false]
        intro q q' _
        rfl
    · intro i V hV l Z
      by_cases he : key o i = (P,E)
      · simpa [p, he] using hd o i V (by simpa [he] using hV) l Z
      · simpa [p, he] using (contDiffAt_const (c := (0 : 𝕜)) :
          ContDiffAt ℝ r (fun _ : Fin l → ℝ => (0 : 𝕜)) 0)
    · intro i
      by_cases he : key o i = (P,E)
      · simpa [p, a, he] using hj o i
      · simpa [p, a, he] using (jetLe_zero (𝕜 := 𝕜) (n := n) (T := T) (r := r)
          (u := u) (o := o) (E := E))
    · exact hq

/-- The away restriction of a grouping is the grouping restricted at source keys. -/
theorem grouped_away (key : G → I → Finset G × Finset (EdgeOf G))
    (f : G → I → Config G n → 𝕜) :
    (groupedTerms key f).away T M = groupedTerms key (fun o i q =>
      if (key o i).1 ⊆ T.ball M o ∧ (key o i).2 ⊆ T.bondsIn (T.ball M o) then 0
      else f o i q) := by
  funext o P E q
  unfold TermFamily.away groupedTerms
  by_cases h : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o)
  · rw [ite_eq_left h]
    symm
    refine (tsum_congr (g := fun _ => (0 : 𝕜)) ?_).trans tsum_zero
    intro i
    by_cases he : key o i = (P,E) <;> simp [he, h]
  · rw [ite_eq_right h]
    apply tsum_congr
    intro i
    by_cases he : key o i = (P,E) <;> simp [he, h]

/-- A source restriction to the outside of the ball, with its own budget. -/
theorem grouped_away_norm (hu : 0 < u) (hs : 0 ≤ s)
    (key : G → I → Finset G × Finset (EdgeOf G))
    (f : G → I → Config G n → 𝕜) (N : G → I → ℝ)
    (hN : ∀ o i, 0 ≤ N o i)
    (hB : ∀ o (S : Finset I),
      ∑ i ∈ S, Real.exp (s * T.load M (key o i).1) *
        (if (key o i).1 ⊆ T.ball M o ∧ (key o i).2 ⊆ T.bondsIn (T.ball M o)
          then 0 else N o i) ≤ B)
    (hl : ∀ o i, DependsOn (f o i) (T.sites (key o i).2 : Set G))
    (hd : ∀ o i q, (∀ e ∈ (key o i).2, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n), ContDiffAt ℝ r (fun z => f o i (rotateSpins A z q)) 0)
    (hj : ∀ o i, T.JetLe r u o (key o i).2 (f o i) (N o i)) :
    ((groupedTerms key f).away T M).NormLe T r M u s B := by
  rw [grouped_away]
  refine grouped_normLe hu hs key _ _ ?_ hB ?_ ?_ ?_
  · intro o i
    split_ifs
    · exact le_rfl
    · exact hN o i
  · intro o i q q' hq
    split_ifs
    · rfl
    · exact hl o i hq
  · intro o i q hq m A
    by_cases h : (key o i).1 ⊆ T.ball M o ∧ (key o i).2 ⊆ T.bondsIn (T.ball M o)
    · simp only [ite_eq_left h]
      exact contDiffAt_const
    · simpa only [ite_eq_right h] using hd o i q hq m A
  · intro o i
    by_cases h : (key o i).1 ⊆ T.ball M o ∧ (key o i).2 ⊆ T.bondsIn (T.ball M o)
    · simpa only [ite_eq_left h] using (jetLe_zero (𝕜 := 𝕜) (n := n) (T := T) (r := r)
        (u := u) (o := o) (E := (key o i).2))
    · simpa only [ite_eq_right h] using hj o i

/-- A nonnegative source majorant with exponential decay gives both the full
weighted sum and the restriction beyond a prescribed length. -/
theorem source_sum_bounds {J : Type} (w N mass length : J → ℝ) (inside : J → Prop)
    {a D A R : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hm : ∀ i, 0 ≤ mass i) (hl : ∀ i, 0 ≤ length i)
    (hw : ∀ S : Finset J, ∑ i ∈ S, mass i ≤ A)
    (hp : ∀ i, w i * N i ≤ D * mass i * Real.exp (-a * length i))
    (hout : ∀ i, ¬ inside i → R ≤ length i) :
    ∀ S : Finset J, (∑ i ∈ S, w i * N i ≤ D*A) ∧
      ∑ i ∈ S, w i * (if inside i then 0 else N i) ≤ D*A*Real.exp (-a*R) := by
  classical
  intro S
  constructor
  · calc
      _ ≤ ∑ i ∈ S, D*mass i := Finset.sum_le_sum fun i _ =>
        (hp i).trans (mul_le_of_le_one_right (mul_nonneg hD (hm i))
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hl i))))
      _ = D * ∑ i ∈ S, mass i := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw S) hD
  · calc
      _ ≤ ∑ i ∈ S, D*mass i*Real.exp (-a*R) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : inside i
        · rw [ite_eq_left hi, mul_zero]
          exact mul_nonneg (mul_nonneg hD (hm i)) (Real.exp_nonneg _)
        · rw [ite_eq_right hi]
          exact (hp i).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hout i hi) (neg_nonpos.mpr ha)))
            (mul_nonneg hD (hm i)))
      _ = (D * ∑ i ∈ S, mass i) * Real.exp (-a*R) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw S) hD)
        (Real.exp_nonneg _)

end SigmaModel.Nominal


