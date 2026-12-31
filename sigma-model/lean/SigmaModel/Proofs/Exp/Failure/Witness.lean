module

public import SigmaModel.Proofs.Exp.Failure.Geometry
public import SigmaModel.Proofs.Exp.Failure.Readout

/-!
# Failure witnesses (L1583–L1585)

The margin estimate can be applied after setting the noise to zero outside the sites
read by the label. The sample at each of these sites is the same as before.
-/

public section

namespace SigmaModel.ExpFailure

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (B : Finset G') (μ : Finset (Mark G G'))
variable (V : Config G' n) (η : Config (X.fixed B μ) n)

open Classical in
/-- The free sites whose noise is read by a difference. -/
@[expose] def witnessSites : StepLabel G G' → Finset (X.free B μ)
  | .prof (.inl e) => Finset.univ.filter fun x => x.val = e.1 ∨ x.val = X.T.tip e
  | .prof (.inr o) | .chart o =>
    Finset.univ.filter fun x => X.T.blockOf X.g X.T' x = o
  | _ => ∅

private theorem margin_of_local (Z : X.free B μ × Fin n → ℝ) (S : Finset (X.free B μ))
    (t : ℝ) (ht : 0 ≤ t)
    (hS : ∀ x ∈ S, ‖fluctuation X B μ V Z x‖ ≤ t) :
    ∃ Z' : X.free B μ × Fin n → ℝ,
      (∀ x, ‖fluctuation X B μ V Z' x‖ ≤ t) ∧
      (∀ x, (∀ hx : x ∈ X.free B μ, (⟨x, hx⟩ : X.free B μ) ∈ S) →
        X.sample B μ V η Z' x = X.sample B μ V η Z x) := by
  classical
  let Z' : X.free B μ × Fin n → ℝ := fun i => if i.1 ∈ S then Z i else 0
  have he (x : X.free B μ) (hx : x ∈ S) :
      fluctuation X B μ V Z' x = fluctuation X B μ V Z x := by
    simp [Z', fluctuation, hx]
  refine ⟨Z', fun x => ?_, fun x hx => sample_eq_at X B μ V η x
    (fun hx' => he _ (hx hx'))⟩
  by_cases hx : x ∈ S
  · rw [he x hx]; exact hS x hx
  · simp only [Z', fluctuation, hx, ite_false]
    change ‖tang (X.parent V x : Amb n) (0 : Amb n)‖ ≤ t
    simpa [tang] using ht

private theorem good_mono {s : StepState n G G'} {A D : Finset G'} (h : X.IsGood s D)
    (hs : A ⊆ D) : X.IsGood s A := by
  classical
  intro f hf hm
  apply h f _ hm
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at hf ⊢
  exact ⟨hs hf.1, hs hf.2⟩

/-- The three conclusions of the margin estimate for a sampled configuration. -/
@[expose] def MarginConclusion (q : Config G n) (o : G') : Prop :=
  (∀ e, endWeight X.g X.T X.T' e o ≠ 0 → ‖X.T.diff q e‖ < X.u / 8) ∧
    ‖(V o : Amb n) - X.chosen (fun _ => none) q o‖ < X.W * X.u / 2 ∧
    ∀ x ∈ X.sites {o}, X.turnSq V q x < (X.Kc * X.u / 2) ^ 2

private theorem edge_failure_impossible (q q' : Config G n) (e : EdgeOf G)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (hu : 0 < X.u)
    (hfail : X.Fails ⟨B, μ, V, q⟩ (.prof (.inl e)))
    (hread : ∀ x, (∀ hx : x ∈ X.free B μ, (⟨x, hx⟩ : X.free B μ) ∈
      witnessSites X B μ (.prof (.inl e))) → q' x = q x)
    (margin : ∀ o ∈ X.place (.prof (.inl e)),
      ¬ X.Near μ 4 (X.g.blockPlace (X.T'.lift o)) → MarginConclusion X V q' o) : False := by
  classical
  let o := X.T.blockOf X.g X.T' e.1
  obtain ⟨hn, hf⟩ := hfail
  change X.u / 4 ≤ ‖X.T.diff q e‖ at hf
  have hnear : ¬ X.Near μ 4 (X.g.blockPlace (X.T'.lift o)) := by
    rintro ⟨k, hk, hd⟩
    apply hn
    exact ⟨k, hk, by linarith [bond_parent_move hg hc e (markPlace X.g X.T X.T' k)]⟩
  have hweight : endWeight X.g X.T X.T' e o ≠ 0 := by
    unfold endWeight
    by_cases h : X.T.blockOf X.g X.T' (X.T.tip e) = o <;> simp [o, h]
  have hb := (margin o (by simp [StepOn.place, o]) hnear).1 e hweight
  have h₁ := hread e.1 (fun hx => by simp [witnessSites])
  have h₂ := hread (X.T.tip e) (fun hx => by simp [witnessSites])
  simp only [Periods.diff] at hb hf
  rw [h₁, h₂] at hb
  linarith

private theorem block_failure_impossible (q q' : Config G n) (o : G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hu : 0 < X.u) (hW : 1 ≤ X.W)
    (hfail : X.Fails ⟨B, μ, V, q⟩ (.prof (.inr o)))
    (hread : ∀ x, (∀ hx : x ∈ X.free B μ, (⟨x, hx⟩ : X.free B μ) ∈
      witnessSites X B μ (.prof (.inr o))) → q' x = q x)
    (margin : ∀ y ∈ X.place (.prof (.inr o)),
      ¬ X.Near μ 4 (X.g.blockPlace (X.T'.lift y)) → MarginConclusion X V q' y) : False := by
  classical
  obtain ⟨hn, hf⟩ := hfail
  change X.W * X.u ≤ ‖(V o : Amb n) - X.chosen (fun _ => none) q o‖ at hf
  have hnear : ¬ X.Near μ 4 (X.g.blockPlace (X.T'.lift o)) := by
    rintro ⟨k, hk, hd⟩
    exact hn ⟨k, hk, by linarith [show 0 ≤ (X.M : ℝ) by positivity]⟩
  have hb := (margin o (by simp [StepOn.place]) hnear).2.1
  have he : X.g.mean (fun k => (q' (X.T.siteOf X.g X.T' o k) : Amb n)) =
      X.g.mean (fun k => (q (X.T.siteOf X.g X.T' o k) : Amb n)) := by
    unfold StepGrid.mean
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only
    rw [hread (X.T.siteOf X.g X.T' o k) (fun hx => by
      simp [witnessSites, blockOf_siteOf hg hc o hk])]
  simp only [StepOn.chosen, he] at hb hf
  linarith [mul_pos (show 0 < X.W by linarith) hu]

private theorem chart_failure_impossible (q q' : Config G n) (o : G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (_hu : 0 < X.u) (_hKc : 1 ≤ X.Kc)
    (hfail : X.Fails ⟨B, μ, V, q⟩ (.chart o))
    (hread : ∀ x, (∀ hx : x ∈ X.free B μ, (⟨x, hx⟩ : X.free B μ) ∈
      witnessSites X B μ (.chart o)) → q' x = q x)
    (margin : ∀ y ∈ X.place (.chart o),
      ¬ X.Near μ 4 (X.g.blockPlace (X.T'.lift y)) → MarginConclusion X V q' y) : False := by
  classical
  obtain ⟨x, hx, hxo, hn, hf⟩ := hfail
  change (X.Kc * X.u) ^ 2 ≤ X.turnSq V q x at hf
  have hnear : ¬ X.Near μ 4 (X.g.blockPlace (X.T'.lift o)) := by
    rintro ⟨k, hk, hd⟩
    apply hn
    have hmove := site_parent_move hg hc x (markPlace X.g X.T X.T' k)
    rw [hxo] at hmove
    exact ⟨k, hk, by linarith⟩
  have hsite : x ∈ X.sites {o} := by
    obtain ⟨k, hk, hEq⟩ := exists_siteOf hg hc x
    rw [hxo] at hEq
    exact Finset.mem_biUnion.mpr ⟨o, by simp, Finset.mem_image.mpr ⟨k, hk, hEq⟩⟩
  have hb := (margin o (by simp [StepOn.place]) hnear).2.2 x hsite
  unfold StepOn.turnSq at hb hf
  rw [hread x (fun _ => by simp [witnessSites, hxo])] at hb
  nlinarith [sq_nonneg (X.Kc * X.u)]

/-- Every occurring failure reads a free site whose tangent noise exceeds the margin. -/
theorem exists_witness (Z : X.free B μ × Fin n → ℝ) (K : ℝ)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) + 1 ≤ X.M) (hu : 0 < X.u) (hW : 1 ≤ X.W)
    (hKc : 1 ≤ X.Kc) (ht : 0 ≤ K⁻¹ * X.p)
    (hmarg : ∀ (Z' : X.free B μ × Fin n → ℝ) (o : G'),
      wide X.g X.T' X.M 1 {o} ⊆ B →
      X.IsGood ⟨B, μ, V, fun x => X.parent V x⟩ (wide X.g X.T' X.M 1 {o}) →
      ¬ X.Near μ 4 (X.g.blockPlace (X.T'.lift o)) →
      (∀ x, ‖fluctuation X B μ V Z' x‖ ≤ K⁻¹ * X.p) →
      MarginConclusion X V (X.sample B μ V η Z') o)
    (l : StepLabel G G') (hB : X.supp l ⊆ B)
    (hgood : X.IsGood ⟨B, μ, V, fun x => X.parent V x⟩ (X.supp l))
    (hfail : X.Fails ⟨B, μ, V, X.sample B μ V η Z⟩ l) :
    ∃ x ∈ witnessSites X B μ l, K⁻¹ * X.p < ‖fluctuation X B μ V Z x‖ := by
  classical
  by_contra h
  push Not at h
  obtain ⟨Z', hnoise, hread⟩ := margin_of_local X B μ V η Z
    (witnessSites X B μ l) (K⁻¹ * X.p) ht h
  have margin (o : G') (ho : o ∈ X.place l)
      (hn : ¬ X.Near μ 4 (X.g.blockPlace (X.T'.lift o))) :
      MarginConclusion X V (X.sample B μ V η Z') o :=
    hmarg Z' o ((wide_subset_support X l o ho).trans hB)
      (good_mono X hgood (wide_subset_support X l o ho)) hn hnoise
  cases l with
  | prof a =>
    cases a with
    | inl e => exact edge_failure_impossible X B μ V _ _ e hg hc hM hu hfail hread margin
    | inr o => exact block_failure_impossible X B μ V _ _ o hg hc hu hW hfail hread margin
  | chart o => exact chart_failure_impossible X B μ V _ _ o hg hc hM hu hKc hfail hread margin
  | _ => exact hfail

end

end SigmaModel.ExpFailure

