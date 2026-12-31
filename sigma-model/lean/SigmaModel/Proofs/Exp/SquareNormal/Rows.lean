module

public import SigmaModel.Proofs.Exp.SquareNormal.Geometry
public import SigmaModel.Proofs.Exp.SquareNormal.Jets
public import SigmaModel.Proofs.Exp.SquareNormal.Kernels

/-!
# Normal jets of the physical rows (L1363–L1374)

Each entry is a difference of unit spins or a normalised mean. The root and mixing
kernels preserve the quadratic normal jet estimate by their absolute row bounds.
-/

public section

namespace SigmaModel.SquareNormal

open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')
variable (s : StepState n G G') (o : G') (h : RowOf G ⊕ G')
variable {E B : ℝ}

private theorem normal_diff {I : Type} [AddCommGroup I] (T : Periods I)
    (Q : Config G' n → Config I n) (f : EdgeOf I)
    (ha : JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) ((Q V f.1 : Amb n) - s.V o)) s.V E)
    (hb : JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n)
      ((Q V (T.tip f) : Amb n) - s.V o)) s.V E) :
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (T.diff (Q V) f)) s.V (2 * E) := by
  have he : (fun V => inner ℝ (s.V o : Amb n) (T.diff (Q V) f)) =
    fun V => inner ℝ (s.V o : Amb n) ((Q V (T.tip f) : Amb n) - s.V o) -
      inner ℝ (s.V o : Amb n) ((Q V f.1 : Amb n) - s.V o) := by
    funext V
    simp only [Periods.diff, inner_sub_right]
    ring
  rw [he, two_mul]
  exact jet_sub hb ha

private theorem normal_sqrt_smul {f : Config G' n → ℝ}
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hc₀ : X.S.c₀ ≤ 1)
    (hf : JetAt 8 X.u' f s.V (2 * E)) :
    JetAt 8 X.u' (fun V => √X.S.c₀ * f V) s.V (2 * (1 + B) * E) := by
  have h := jet_smul hf (√X.S.c₀)
  apply jet_mono h
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : √X.S.c₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hc₀
  calc
    _ ≤ 1 * (2 * E) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by nlinarith

variable (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
variable (ho : X.IsRowAt h o) (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
include hg hc ho hM

private theorem normal_fine_row (Q : Config G' n → Config G n)
    (ρ : Fin 2 × X.edges s.B) (hr : h = Sum.inl (ρ.1, (ρ.2 : EdgeOf G)))
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hc₀ : X.S.c₀ ≤ 1)
    (hroot : Summable (fun f => ‖X.ker.root ρ.2 f‖) ∧
      ∑' f, ‖X.ker.root ρ.2 f‖ ≤ B)
    (hQ : ∀ x : G, X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100 →
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) ((Q V x : Amb n) - s.V o)) s.V E) :
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n)
      ((X.quad s.B (Q V) V).X ρ)) s.V (2 * (1 + B) * E) := by
  classical
  have hd (f : EdgeOf G) (hf : PlaceLe X.T (rowP X h) (X.T.bondPlace f) (cutRange X.M)) :
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (X.T.diff (Q V) f)) s.V (2 * E) := by
    obtain ⟨h₁, h₂⟩ := fine_edge_near_row X hg hc ho hM hf
    exact normal_diff X s o X.T Q f (hQ _ h₁) (hQ _ h₂)
  by_cases hρ : ρ.1 = 0
  · have hf : PlaceLe X.T (rowP X h) (X.T.bondPlace ρ.2) (cutRange X.M) := by
      rw [hr]
      exact PlaceLe.of_plane (by simp [rowP, rowPlace, placeDist, euclNorm])
    have hh := normal_sqrt_smul X s hE hB hc₀ (hd ρ.2 hf)
    simpa only [EnergyData.X, hρ, ite_true, StepOn.quad, StepOn.energyIn,
      inner_smul_right] using hh
  · have ha : ∑ f : X.edges s.B, |X.ker.root ρ.2 f| ≤ B := by
      simpa only [Real.norm_eq_abs] using
        finite_abs_sum (X.ker.root ρ.2) Subtype.val Subtype.val_injective hroot
    have hh := jet_weighted_sum (V := s.V) Finset.univ
      (fun f : X.edges s.B => X.ker.root ρ.2 f)
      (fun f V => inner ℝ (s.V o : Amb n) (X.T.diff (Q V) f))
      (show 0 ≤ 2 * E by positivity) ha (fun f _ hf => hd f (by
        rw [hr]
        exact fine_root_place X hf))
    apply jet_mono
    · simpa only [EnergyData.X, hρ, ite_false, StepOn.quad, StepOn.energyIn,
        inner_sum, inner_smul_right, smul_eq_mul] using hh
    · nlinarith

private theorem normal_coarse_row (Q : Config G' n → Config G n)
    (ρ : Fin 2 × X.T'.bondsIn s.B)
    (hr : PlaceLe X.T (rowP X h) (coarseP X ρ.2) (cutRange X.M))
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hc₀ : X.S.c₀ ≤ 1)
    (hroot : Summable (fun f => ‖X.ker.root' ρ.2 f‖) ∧
      ∑' f, ‖X.ker.root' ρ.2 f‖ ≤ B)
    (hV : ∀ Y : G', X.T.dist (X.T.blockBase X.g X.T' o)
      (X.T.blockBase X.g X.T' Y) ≤ X.M / 100 →
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) ((V Y : Amb n) - s.V o)) s.V E) :
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n)
      ((X.quad s.B (Q V) V).ζ ρ)) s.V (2 * (1 + B) * E) := by
  classical
  have hd (f : EdgeOf G') (hf : PlaceLe X.T (rowP X h) (coarseP X f) (2 * cutRange X.M)) :
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (X.T'.diff V f)) s.V (2 * E) := by
    obtain ⟨h₁, h₂⟩ := coarse_edge_near_row X hg hc ho hM hf
    exact normal_diff X s o X.T' id f (hV _ h₁) (hV _ h₂)
  by_cases hρ : ρ.1 = 0
  · have hf := hr.mono (by linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)] :
        (cutRange X.M : ℝ) ≤ 2 * cutRange X.M)
    have hh := normal_sqrt_smul X s hE hB hc₀ (hd ρ.2 hf)
    simpa only [EnergyData.ζ, hρ, ite_true, EnergyData.Long, StepOn.quad, StepOn.energyIn,
      Bool.false_eq_true, false_and, ite_false, inner_smul_right] using hh
  · have ha : ∑ f : X.T'.bondsIn s.B, |X.ker.root' ρ.2 f| ≤ B := by
      simpa only [Real.norm_eq_abs] using
        finite_abs_sum (X.ker.root' ρ.2) Subtype.val Subtype.val_injective hroot
    have hh := jet_weighted_sum (V := s.V) Finset.univ
      (fun f : X.T'.bondsIn s.B => X.ker.root' ρ.2 f)
      (fun f V => inner ℝ (s.V o : Amb n) (X.T'.diff V f))
      (show 0 ≤ 2 * E by positivity) ha (fun f _ hf => hd f (by
        simpa only [two_mul] using hr.trans (coarse_root_place X hc hf)))
    apply jet_mono
    · simpa only [EnergyData.ζ, EnergyData.X', hρ, ite_false, StepOn.quad,
        StepOn.energyIn, Bool.false_eq_true, one_smul, inner_sum, inner_smul_right,
        smul_eq_mul] using hh
    · nlinarith

private theorem normal_mixed_row (Q : Config G' n → Config G n)
    {c : ℝ} (hc₀ : X.S.c₀ ≤ 1) (hc' : 0 ≤ c) (hB : 0 ≤ B)
    (hK : X.O.IsBounded X.g c B) (hE : 0 ≤ E)
    (hV : ∀ Y : G', X.T.dist (X.T.blockBase X.g X.T' o)
      (X.T.blockBase X.g X.T' Y) ≤ X.M / 100 →
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) ((V Y : Amb n) - s.V o)) s.V E)
    (ρ : Fin 2 × X.edges s.B ⊕ s.B)
    (hρ : Sum.map (Prod.map id Subtype.val) Subtype.val ρ = h) :
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) ((X.quad s.B (Q V) V).zw ρ))
      s.V (B * (2 * (1 + B) * E)) := by
  classical
  have ha : ∑ f : Fin 2 × X.T'.bondsIn s.B, |X.ker.isoM h (f.1, f.2)| ≤ B := by
    have hinj : Function.Injective (fun f : Fin 2 × X.T'.bondsIn s.B =>
        ((f.1, (f.2 : EdgeOf G')) : RowOf G')) := by
      intro a b he
      exact Prod.ext (congrArg (fun r : RowOf G' => r.1) he)
        (Subtype.ext (congrArg (fun r : RowOf G' => r.2) he))
    simpa only [Real.norm_eq_abs] using
      finite_abs_sum (X.ker.isoM h) _ hinj (isoM_sum X hc' hB hK hg h)
  have hζ (f : Fin 2 × X.T'.bondsIn s.B) (hf : X.ker.isoM h (f.1, f.2) ≠ 0) :
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) ((X.quad s.B (Q V) V).ζ f))
        s.V (2 * (1 + B) * E) := by
    have hp := isoM_place X hc (h := h) (f := (f.1, f.2.val)) hf
    exact normal_coarse_row X s o h hg hc ho hM Q f hp hE hB hc₀
      (coarse_root_sum X hc' hK f.2) hV
  have hh := jet_weighted_sum (V := s.V) Finset.univ
    (fun f : Fin 2 × X.T'.bondsIn s.B => X.ker.isoM h (f.1, f.2))
    (fun f V => inner ℝ (s.V o : Amb n) ((X.quad s.B (Q V) V).ζ f))
    (show 0 ≤ 2 * (1 + B) * E by positivity) ha (fun f _ hf => hζ f hf)
  simp only [EnergyData.zw, inner_sum, inner_smul_right]
  change JetAt 8 X.u' (fun V => ∑ f : Fin 2 × X.T'.bondsIn s.B,
    X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (f.1, f.2) *
      inner ℝ (s.V o : Amb n) ((X.quad s.B (Q V) V).ζ f)) s.V _
  rw [hρ]
  exact hh

theorem normal_phys_bound (Q : Config G' n → Config G n)
    {c : ℝ} (hc₀ : X.S.c₀ ≤ 1) (hc' : 0 ≤ c) (hB : 0 ≤ B)
    (hK : X.O.IsBounded X.g c B) (hE : 0 ≤ E)
    (hQ : ∀ x : G, X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100 →
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) ((Q V x : Amb n) - s.V o)) s.V E)
    (hV : ∀ Y : G', X.T.dist (X.T.blockBase X.g X.T' o)
      (X.T.blockBase X.g X.T' Y) ≤ X.M / 100 →
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) ((V Y : Amb n) - s.V o)) s.V E)
    (hObs : ∀ Y : s.B, h = Sum.inr Y →
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) ((X.quad s.B (Q V) V).obs Y))
        s.V (2 * E)) :
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (X.phys s.B (Q V) V h)) s.V
      (2 * (1 + B) ^ 2 * E) := by
  classical
  have hzw := normal_mixed_row X s o h hg hc ho hM Q hc₀ hc' hB hK hE hV
  rcases h with ρ | Y
  · rcases ρ with ⟨i, e⟩
    by_cases he : e ∈ X.edges s.B
    · let ρ : Fin 2 × X.edges s.B := (i, ⟨e, he⟩)
      have hx := normal_fine_row X s o (Sum.inl (i, e)) hg hc ho hM Q ρ rfl
        hE hB hc₀ (fine_root_sum X hc' hK e) hQ
      have hz := hzw (Sum.inl ρ) rfl
      have hh := jet_sub hx hz
      have ht : 2 * (1 + B) * E + B * (2 * (1 + B) * E) = 2 * (1 + B) ^ 2 * E := by ring
      rw [← ht]
      simpa only [StepOn.phys, dite_eq_left he, inner_sub_right, ρ] using hh
    · simp only [StepOn.phys, dite_eq_right he, inner_zero_right]
      exact jet_mono (jet_const (0 : ℝ)) (by simp; positivity)
  · by_cases hy : Y ∈ s.B
    · have hx := jet_mono (hObs ⟨Y, hy⟩ rfl) (show 2 * E ≤ 2 * (1 + B) * E by nlinarith)
      have hz := hzw (Sum.inr ⟨Y, hy⟩) rfl
      have hh := jet_sub hx hz
      have ht : 2 * (1 + B) * E + B * (2 * (1 + B) * E) = 2 * (1 + B) ^ 2 * E := by ring
      rw [← ht]
      simpa only [StepOn.phys, dite_eq_left hy, inner_sub_right] using hh
    · simp only [StepOn.phys, dite_eq_right hy, inner_zero_right]
      exact jet_mono (jet_const (0 : ℝ)) (by simp; positivity)

end SigmaModel.SquareNormal


