module

public import SigmaModel.Proofs.Exp.IntegralBase.EnergyConst

/-! Readout of the local exponent in SelectionIntegralBase, L1433–L1456. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (q' : Config G n)

private theorem rowStat_q_congr (ρ : RowOf G ⊕ G')
    (hfix : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x) :
    X.rowStat {s with q := q'} ρ = X.rowStat s ρ := by
  dsimp only [StepOn.rowStat]
  rw [resid_q_congr X s q' hfix]

private theorem rowFar_near_congr (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (ρ : RowOf G ⊕ G')
    (hfix : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x)
    (h : AgreeNear X s q' (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ))
      ((cutRange X.M : ℝ) + X.g.side + 1)) :
    X.rowFar {s with q := q'} ρ = X.rowFar s ρ := by
  dsimp only [StepOn.rowFar]
  rw [rowRest_near_congr X s q' hg hc havg ρ hfix h, rowStat_q_congr X s q' ρ hfix]

private theorem bondFar_near_congr (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (f : X.T'.bondsIn s.B)
    (h : AgreeNear X s q' (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
      (2 * (cutRange X.M : ℝ) + X.g.side + 1)) :
    X.bondFar {s with q := q'} f = X.bondFar s f := by
  let D := X.quad s.B s.q s.V
  let D' := X.quad s.B q' s.V
  have hU : D'.U f = D.U f :=
    energy_U_congr X s q' hg hc false (fun _ => none) f (by simp) h
  obtain ⟨_,hZ,hN⟩ := energy_output_projections X s q' false (fun _ => none)
  change X.beyond s.m 5 _ (D'.U f + D'.Z f + ∑ i, D'.N (Sum.inl (i,f))) =
    X.beyond s.m 5 _ (D.U f + D.Z f + ∑ i, D.N (Sum.inl (i,f)))
  have hZ' : D'.Z = D.Z := hZ
  have hN' : D'.N = D.N := hN
  rw [hU,hZ',hN']

theorem locExp_q_congr (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (o : G')
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hfix : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x)
    (h : AgreeNear X s q' (X.g.blockPlace (X.T'.lift o)) (3 * X.M)) :
    X.locExp {s with q := q'} o = X.locExp s o := by
  classical
  let t := (cutRange X.M : ℝ) + X.g.side + 1
  have ht : t ≤ X.M := by dsimp [t]; linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M)]
  have he : (∑ e ∈ X.edges s.B, endWeight X.g X.T X.T' e o *
        ∑ i, X.rowFar {s with q := q'} (Sum.inl (i,e))) =
      ∑ e ∈ X.edges s.B, endWeight X.g X.T X.T' e o * ∑ i, X.rowFar s (Sum.inl (i,e)) := by
    apply Finset.sum_congr rfl
    intro e he
    by_cases hw : endWeight X.g X.T X.T' e o = 0
    · simp [hw]
    · have hdist := fine_anchor_distance X hg hc e o hw
      have h' := AgreeNear.transfer X s q' h (b := X.T.bondPlace e) (t := t) (by
        linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M)])
      apply congrArg (endWeight X.g X.T X.T' e o * ·)
      apply Finset.sum_congr rfl
      intro i hi
      exact rowFar_near_congr X s q' hg hc havg (Sum.inl (i,e)) hfix h'
  have hY : (∑ Y ∈ s.B.filter (· = o), X.rowFar {s with q := q'} (Sum.inr Y)) =
      ∑ Y ∈ s.B.filter (· = o), X.rowFar s (Sum.inr Y) := by
    apply Finset.sum_congr rfl
    intro Y hY
    have hYo := (Finset.mem_filter.mp hY).2
    subst Y
    exact rowFar_near_congr X s q' hg hc havg (Sum.inr o) hfix (fun x hx =>
      h x (hx.trans (by linarith [Nat.cast_nonneg (α:=ℝ) X.M])))
  have hf : (∑ f : X.T'.bondsIn s.B, coarseEndWeight X.T' f.1 o *
        X.bondFar {s with q := q'} f) =
      ∑ f : X.T'.bondsIn s.B, coarseEndWeight X.T' f.1 o * X.bondFar s f := by
    apply Finset.sum_congr rfl
    intro f hf
    by_cases hw : coarseEndWeight X.T' f.1 o = 0
    · simp [hw]
    · have hdist := coarse_anchor_distance X hg hc f.val o hw
      have h' := AgreeNear.transfer X s q' h
        (b := X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
        (t := 2*(cutRange X.M : ℝ)+X.g.side+1) (by
          linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M), Nat.cast_nonneg (α:=ℝ) X.g.side])
      rw [bondFar_near_congr X s q' hg hc f h']
  have hj : (∑ x ∈ (X.free s.B s.m).filter (fun x => X.T.blockOf X.g X.T' x = o),
        X.beyond s.m 14 (X.T.sitePlace x) (Real.log (inner ℝ (X.parent s.V x : Amb n) (q' x)))) =
      ∑ x ∈ (X.free s.B s.m).filter (fun x => X.T.blockOf X.g X.T' x = o),
        X.beyond s.m 14 (X.T.sitePlace x)
          (Real.log (inner ℝ (X.parent s.V x : Amb n) (s.q x))) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hdist := block_parent_distance X hg hc x
    rw [hx'] at hdist
    rw [h x (hdist.trans (by linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M)]))]
  have hp (Y : X.T'.plaquettesIn s.B) :
      X.plaquetteFar {s with q := q'} Y = X.plaquetteFar s Y := by
    obtain ⟨_,_,hN⟩ := energy_output_projections X s q' false (fun _ => none)
    dsimp only [StepOn.plaquetteFar, StepOn.quad]
    rw [hN]
  dsimp only [StepOn.locExp]
  simp only [he,hY,hf,hj,hp]

end SigmaModel.IntegralBase



