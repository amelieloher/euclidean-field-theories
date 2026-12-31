module

public import SigmaModel.Proofs.Step.FormalBounds.AffineReplacement
public import SigmaModel.Proofs.Step.FormalBounds.ReplacementMean
public import SigmaModel.Proofs.Step.FormalBounds.BaseBounds

/-!
# Uniform finite interpolation gives the replacement bound (L2050–L2060)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The five coefficient comparison bounds at one origin. -/
@[expose] def OriginDiff (I J : FormalInput G G') (ω : Leg G G' → ℝ) (Y : G') (N : ℝ) : Prop :=
  (∀ j ≤ 7, (PowerSeries.coeff j (I.exponentAt Y - J.exponentAt Y)).NormLe ω N) ∧
  (∀ j ≤ 5, (I.lowCoef j Y - J.lowCoef j Y).NormLe ω N) ∧
  (I.second Y - J.second Y).NormLe ω N ∧
  (I.fourth Y - J.fourth Y).NormLe ω N ∧
  ∀ j ≤ 6, (PowerSeries.coeff j (I.energyAt Y - J.energyAt Y)).NormLe ω N

theorem originDiff_mono {I J : FormalInput G G'} {ω : Leg G G' → ℝ} {Y : G'}
    {M N : ℝ} (h : OriginDiff I J ω Y M) (hle : M ≤ N) : OriginDiff I J ω Y N :=
  ⟨fun j hj => normLe_mono (h.1 j hj) hle, fun j hj => normLe_mono (h.2.1 j hj) hle,
    normLe_mono h.2.2.1 hle, normLe_mono h.2.2.2.1 hle,
    fun j hj => normLe_mono (h.2.2.2.2 j hj) hle⟩

private theorem originDiff_zero {I J : FormalInput G G'} {ω : Leg G G' → ℝ} {Y : G'} {K : ℝ}
    (hK : 0 < K) (h : ∀ s : ℝ, 0 < s → s ≤ 1 → OriginDiff I J ω Y (K * s)) :
    OriginDiff I J ω Y 0 := by
  have hz (F : Gram G G') (hF : ∀ s : ℝ, 0 < s → s ≤ 1 → F.NormLe ω (K * s)) :
      F.NormLe ω 0 := by
    refine ⟨(hF 1 zero_lt_one le_rfl).1, fun S => ?_⟩
    by_contra! hn
    let N := ∑ m ∈ S, |MvPowerSeries.coeff m F| * monomialWeight ω m
    have hN : 0 < N := hn
    let s := min 1 (N / (2 * K))
    have hs : 0 < s := lt_min zero_lt_one (div_pos hN (by positivity))
    have hs' : s ≤ 1 := min_le_left _ _
    have he := (hF s hs hs').2 S
    change N ≤ K * s at he
    have hs'' : K * s ≤ N / 2 := by
      calc
        _ ≤ K * (N / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
        _ = _ := by field_simp
    linarith
  exact ⟨fun j hj => hz _ (fun s hs hs' => (h s hs hs').1 j hj),
    fun j hj => hz _ (fun s hs hs' => (h s hs hs').2.1 j hj),
    hz _ (fun s hs hs' => (h s hs hs').2.2.1),
    hz _ (fun s hs hs' => (h s hs hs').2.2.2.1),
    fun j hj => hz _ (fun s hs hs' => (h s hs hs').2.2.2.2 j hj)⟩

private theorem originDiff_triangle {I J : FormalInput G G'} {ω : G' → Leg G G' → ℝ}
    {N : ℝ} (hI : FormalOriginBounds I ω N) (hJ : FormalOriginBounds J ω N) (Y : G') :
    OriginDiff I J (ω Y) Y (N + N) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hI Y
  obtain ⟨h₁', h₂', h₃', h₄', h₅'⟩ := hJ Y
  refine ⟨fun j hj => ?_, fun j hj => normLe_sub (h₂ j hj) (h₂' j hj),
    normLe_sub h₃ h₃', normLe_sub h₄ h₄', fun j hj => ?_⟩
  · rw [map_sub]
    exact normLe_sub (h₁ j hj) (h₁' j hj)
  · rw [map_sub]
    exact normLe_sub (h₅ j hj) (h₅' j hj)

theorem smallOn_mono {I : FormalInput G G'} {c B C : ℝ}
    (h : I.ops.SmallOn I.grid I.fine I.coarse c B) (hle : B ≤ C) :
    I.ops.SmallOn I.grid I.fine I.coarse c C :=
  ⟨kernel_mono h.cov hle hle, kernel_mono h.pred hle hle, kernel_mono h.avg hle hle,
    kernel_mono h.root hle hle, kernel_mono h.root' hle hle, kernel_mono h.isoM hle hle,
    kernel_mono h.isoN hle hle⟩

theorem inBox_mono {A : PolyCoef} {σ : ℕ × ℕ → ℝ} {B C : ℝ}
    (h : InBox σ (fun _ => B) A) (hle : B ≤ C) : InBox σ (fun _ => C) A :=
  fun k hk S => (h k hk S).trans hle

variable {p : BoundParams}

@[expose] noncomputable def enlargedParams (p : BoundParams) : BoundParams :=
  { p with B := p.B + 6866 }

private def enlargeData (d : BoundData p) : BoundData (enlargedParams p) where
  X := d.X
  X' := d.X'
  groupX := d.groupX
  groupX' := d.groupX'
  I := d.I
  lawful := d.lawful
  side_eq := d.side_eq
  coarse := d.coarse
  n_eq := d.n_eq
  c₀_eq := d.c₀_eq
  nonempty := d.nonempty
  small := smallOn_mono d.small (by dsimp [enlargedParams]; linarith)
  box := inBox_mono d.box (by dsimp [enlargedParams]; linarith)

private def replacedData (d : BoundData p) (U : StepOps d.X d.X') (A : PolyCoef)
    (hU : U.SmallOn d.I.grid d.I.fine d.I.coarse p.c p.B)
    (hA : InBox p.σ (fun _ => p.B) A) : BoundData p where
  X := d.X
  X' := d.X'
  groupX := d.groupX
  groupX' := d.groupX'
  I := { d.I with ops := U, poly := A }
  lawful := d.lawful
  side_eq := d.side_eq
  coarse := d.coarse
  n_eq := d.n_eq
  c₀_eq := d.c₀_eq
  nonempty := d.nonempty
  small := hU
  box := hA

private def nodeData (d : BoundData p) (L : ReplacementLine d.I p.c p.σ) (j : ℝ)
    (h : L.B j ≤ (enlargedParams p).B) : BoundData (enlargedParams p) where
  X := d.X
  X' := d.X'
  groupX := d.groupX
  groupX' := d.groupX'
  I := L.input j
  lawful := d.lawful
  side_eq := d.side_eq
  coarse := d.coarse
  n_eq := d.n_eq
  c₀_eq := d.c₀_eq
  nonempty := d.nonempty
  small := smallOn_mono (I := L.input j) (L.bounded_ops j) h
  box := inBox_mono (L.bounded_poly j) h

private theorem line_pair_sums {I : FormalInput G G'} {c : ℝ} {σ : ℕ × ℕ → ℝ}
    (L : ReplacementLine I c σ) :
    ∀ t, (L.input t).HasPairSums := by
  intro t
  obtain ⟨a, K, ha, hK, h⟩ := uniform_base_bounds (p := L.params t) L.rate_pos
    L.lawful.side_pos (L.bound_nonneg t) L.poly_pos
  exact (h (L.data t)).2.1

private theorem line_diff (d : BoundData p) (L : ReplacementLine d.I p.c p.σ)
    {C H : d.X → d.X → ℝ} (hC : ∀ t x y, (L.ops t).cov x y = C x y + t * H x y)
    {a N s : ℝ} (ha : 0 < a) (hN : 0 < N) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : ∀ j : ℕ, j ≤ 6866 → FormalOriginBounds (L.input j)
      (anchorWeight d.I.grid d.I.fine d.I.coarse a) N) (Y : d.X') :
    OriginDiff (L.input 0) (L.input s) (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) Y
      (s * interpolationConstant 6866 * N) := by
  have hω := anchorWeight_one_le d.I.grid d.I.fine d.I.coarse ha.le Y
  have hS := line_pair_sums L
  have hLip {F : ℝ → Gram d.X d.X'} (hF : GramCurve 6866 F)
      (hN' : ∀ j : ℕ, j ≤ 6866 →
        (F j).NormLe (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) N) :
      (F 0 - F s).NormLe (anchorWeight d.I.grid d.I.fine d.I.coarse a Y)
        (s * interpolationConstant 6866 * N) := by
    simpa only [neg_sub] using normLe_neg
      (gramCurve_lip hF (fun l => zero_le_one.trans (hω l)) hN.le hN' hs hs')
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [map_sub]
    have hcurve : GramCurve 6866 (fun t => PowerSeries.coeff j ((L.input t).exponentAt Y)) :=
      gramCurve_mono (L.exponent_curve Y j hj) (show 433 ≤ 6866 by decide)
    have hbound (k : ℕ) (hk : k ≤ 6866) :
        (PowerSeries.coeff j ((L.input k).exponentAt Y)).NormLe
          (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) N := (h k hk Y).1 j hj
    exact hLip (F := fun t => PowerSeries.coeff j ((L.input t).exponentAt Y)) hcurve hbound
  · exact hLip (F := fun t => (L.input t).lowCoef j Y)
      (L.lowCoef_curve hC hS Y j hj) (fun k hk => (h k hk Y).2.1 j hj)
  · exact hLip (F := fun t => (L.input t).second Y)
      (L.second_curve hC hS Y) (fun k hk => (h k hk Y).2.2.1)
  · exact hLip (F := fun t => (L.input t).fourth Y)
      (L.fourth_curve hC hS Y) (fun k hk => (h k hk Y).2.2.2.1)
  · rw [map_sub]
    have hcurve : GramCurve 6866 (fun t => PowerSeries.coeff j ((L.input t).energyAt Y)) :=
      gramCurve_mono (L.energy_curve Y j (by omega)) (show 2 ≤ 6866 by decide)
    have hbound (k : ℕ) (hk : k ≤ 6866) :
        (PowerSeries.coeff j ((L.input k).energyAt Y)).NormLe
          (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) N := (h k hk Y).2.2.2.2 j hj
    exact hLip (F := fun t => PowerSeries.coeff j ((L.input t).energyAt Y)) hcurve hbound

private theorem small_replacement (d : BoundData p) (hc : 0 < p.c)
    (hσ : ∀ k, 0 < p.σ k) (hB : 0 ≤ p.B)
    {a N : ℝ} (ha : 0 < a) (hN : 0 < N)
    (h : ∀ e : BoundData (enlargedParams p), FormalOriginBounds e.I
      (anchorWeight e.I.grid e.I.fine e.I.coarse a) N)
    (U : StepOps d.X d.X') (A : PolyCoef) {t s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (ht : t ≤ s) (hU : (d.I.ops.sub U).SmallOn d.I.grid d.I.fine d.I.coarse p.c t)
    (hA : InBox p.σ (fun _ => t) (d.I.poly - A)) (Y : d.X') :
    OriginDiff d.I { d.I with ops := U, poly := A }
      (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) Y
      (s * interpolationConstant 6866 * N) := by
  let L := ReplacementLine.affine d hc hσ hB U A hs ht hU hA
  have hnode (j : ℕ) (hj : j ≤ 6866) : L.B j ≤ (enlargedParams p).B := by
    change p.B + |(j : ℝ)| ≤ p.B + 6866
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add_right (by exact_mod_cast hj) _
  have hnode' (j : ℕ) (hj : j ≤ 6866) : FormalOriginBounds (L.input j)
      (anchorWeight d.I.grid d.I.fine d.I.coarse a) N := h (nodeData d L j (hnode j hj))
  have hC (u : ℝ) (x y : d.X) :
      (L.ops u).cov x y = d.I.ops.cov x y + u * ((U.cov x y - d.I.ops.cov x y) / s) :=
    affine_cov d.I.ops U s u x y
  have hdiff := line_diff d L hC ha hN hs.le hs' hnode' Y
  have h0 : L.input 0 = d.I := by
    change ({ d.I with
      ops := affineOps d.I.ops U s 0
      poly := affinePoly d.I.poly A s 0 } : FormalInput d.X d.X') = d.I
    rw [affineOps_zero, affinePoly_zero]
  have h1 : L.input s = { d.I with ops := U, poly := A } := by
    change ({ d.I with
      ops := affineOps d.I.ops U s s
      poly := affinePoly d.I.poly A s s } : FormalInput d.X d.X') = _
    rw [affineOps_end _ _ hs.ne', affinePoly_end _ _ hs.ne']
  rwa [h0, h1] at hdiff

theorem uniform_all_bounds (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B)
    (hσ : ∀ k, 0 < p.σ k) : ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ d : BoundData p,
      FormalOriginBounds d.I (anchorWeight d.I.grid d.I.fine d.I.coarse a) K ∧
      FormalConnectedBounds d.I (anchorWeight d.I.grid d.I.fine d.I.coarse a) a K ∧
      FormalReplacementBounds d.I (anchorWeight d.I.grid d.I.fine d.I.coarse a)
        p.c p.B K p.σ := by
  obtain ⟨a, N, ha, hN, h⟩ := uniform_base_bounds (p := enlargedParams p) hc hl
    (by dsimp [enlargedParams]; positivity) hσ
  let K := (2 + interpolationConstant 6866) * N
  have hK : 0 < K := mul_pos (by linarith [interpolationConstant_nonneg 6866]) hN
  have hNK : N ≤ K := le_mul_of_one_le_left hN.le (by
    linarith [interpolationConstant_nonneg 6866])
  refine ⟨a, K, ha, hK, fun d => ?_⟩
  have hbase := h (enlargeData d)
  refine ⟨fun Y => ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hbase.1 Y
    exact ⟨fun j hj => normLe_mono (h₁ j hj) hNK, fun j hj => normLe_mono (h₂ j hj) hNK,
      normLe_mono h₃ hNK, normLe_mono h₄ hNK, fun j hj => normLe_mono (h₅ j hj) hNK⟩
  · refine ⟨hbase.2.1, fun Y i hi j hj => ?_⟩
    obtain ⟨b, hb, hb', hb''⟩ := hbase.2.2 Y i hi j hj
    exact ⟨b, hb, hb', fun S => (hb'' S).trans hNK⟩
  · intro U A t ht hU hA hΔ hδ
    dsimp only
    intro Y
    change OriginDiff d.I { d.I with ops := U, poly := A }
      (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) Y (K * t)
    have hlarge : 1 ≤ t → OriginDiff d.I { d.I with ops := U, poly := A }
        (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) Y (K * t) := by
      intro ht'
      apply originDiff_mono (originDiff_triangle hbase.1
        (h (enlargeData (replacedData d U A hU hA))).1 Y)
      calc
        _ = 2 * N := by ring
        _ ≤ K := mul_le_mul_of_nonneg_right (by
          linarith [interpolationConstant_nonneg 6866]) hN.le
        _ ≤ _ := le_mul_of_one_le_right hK.le ht'
    by_cases ht' : 1 ≤ t
    · exact hlarge ht'
    have hsmall (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (hts : t ≤ s) :
        OriginDiff d.I { d.I with ops := U, poly := A }
          (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) Y (K * s) := by
      apply originDiff_mono (small_replacement d hc hσ hB ha hN (fun e => (h e).1)
        U A hs hs' hts hΔ hδ Y)
      calc
        _ = (interpolationConstant 6866 * N) * s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hN.le) hs.le
    by_cases hz : t = 0
    · rw [hz, mul_zero]
      exact originDiff_zero hK (fun s hs hs' => hsmall s hs hs' (by simpa [hz] using hs.le))
    · exact hsmall t (lt_of_le_of_ne ht (Ne.symm hz)) (le_of_not_ge ht') le_rfl

end SigmaModel.FormalBoundsEstimates
