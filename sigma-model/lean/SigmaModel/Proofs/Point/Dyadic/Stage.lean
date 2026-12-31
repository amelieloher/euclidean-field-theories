module

public import SigmaModel.Proofs.Point.Dyadic.Group
public import SigmaModel.Proofs.Point.Dyadic.Weights
public import SigmaModel.Proofs.Point.Dyadic.Geometry
public import SigmaModel.Proofs.Point.Dyadic.Dual
public import SigmaModel.Proofs.Cost.LabelOne.Averages
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Applying the return estimate to a grouped scalar defect at L7644–L7648. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.PointDyadic

noncomputable section

/-- One comparison period and the scales of the grouped return. -/
structure Comparison {n l L j J : ℕ} (T : ℕ → ℕ) [∀ k, NeZero (T k)]
    (g : ℕ → StepGrid) (b B : ℕ → ℝ) (β : ℝ) (D : SpinPredictionData n l g b 0)
    (p : ℝ≥0) (M A C Cr Cm : ℝ) where
  hn : 3 ≤ n
  hR : 3 ≤ T 0
  hL : 2 ≤ L
  hjJ : j < J
  hβ : 0 < β
  hmoment : 2 ≤ p
  hM : 0 < M
  hC : 0 < C
  hCr : 0 < Cr
  hCm : 1 ≤ Cm
  hA : 0 ≤ A
  grid : ∃ φ, g = fun _ => ordinaryGrid φ L
  regular : ∃ Ag, ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k
  compat : (rectChain T T).IsCompatible g J
  side : L ^ J ≤ T 0
  strength : ∀ i ≤ j, 1 ≤ B i ∧ 1 < b i ∧ B i / 2 ≤ b i
  row : ∀ i ≤ j, ∀ y, ∑ z, spinDecay
    (((rectChain T T).per i).dist y z) ≤ Cm
  col : ∀ i ≤ j, ∀ z, ∑ y, spinDecay
    (((rectChain T T).per i).dist y z) ≤ Cm
  localError : ∀ i < j, ∀ x, DefectField g b β D (rectChain T T) i x p M C

private theorem return_numeric {C Cr Cm W s B b N₁ N₂ N u₁ u₂ : ℝ} {L i : ℕ}
    (hC : 0 < C) (hCr : 0 < Cr) (hCm : 1 ≤ Cm) (hW : 0 ≤ W) (hs : 0 < s)
    (hstr : 1 ≤ B ∧ 1 < b ∧ B/2 ≤ b) (hN₁ : 0 ≤ N₁) (_hN₂ : 0 ≤ N₂)
    (hu₂ : u₂ ≤ C*spinNoise b^2*W*Cm*N)
    (hu₁ : u₁ ≤ C*spinNoise b^2*W*Cm*N₁)
    (hcount : N ≤ min N₁ ((L : ℝ)^i*N₂)) {M : ℝ} (hN : 0 ≤ N) :
    Cr*((L : ℝ)^i*B.sqrt/s*u₂ + B^(-M)*u₁) ≤
      2*C*Cm*Cr*W*((L : ℝ)^i/(s*B.sqrt)*min N₁ ((L : ℝ)^i*N₂) + B^(-M)*N₁) := by
  obtain ⟨hB,hb,hhalf⟩ := hstr
  have hnoise : spinNoise b^2 ≤ 2/B := by
    rw [SpinPredictionBounds.noise_sq (by linarith : 0 < b), inv_eq_one_div]
    exact (div_le_div_iff₀ (by linarith : 0 < b) (by linarith : 0 < B)).2 (by linarith)
  have hnoise₁ : spinNoise b^2 ≤ 1 := by
    rw [SpinPredictionBounds.noise_sq (by linarith : 0 < b)]
    exact inv_le_one_of_one_le₀ hb.le
  have hmain : u₂ ≤ (2*C*Cm*W/B)*min N₁ ((L : ℝ)^i*N₂) := by
    refine hu₂.trans ?_
    have he : C * spinNoise b^2 * W * Cm ≤ 2*C*Cm*W/B := by
      calc
        _ ≤ C*(2/B)*W*Cm := by gcongr
        _ = _ := by ring
    exact mul_le_mul he hcount hN (by positivity)
  have hmass : u₁ ≤ 2*C*Cm*W*N₁ := by
    refine hu₁.trans ?_
    have he : C*spinNoise b^2*W*Cm ≤ 2*C*Cm*W := by
      calc
        _ ≤ C*1*W*Cm := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC.le hW) (zero_le_one.trans hCm)]
    exact mul_le_mul_of_nonneg_right he hN₁
  have hSqrt : 0 < B.sqrt := Real.sqrt_pos.mpr (by linarith)
  calc
    _ ≤ Cr*((L : ℝ)^i*B.sqrt/s *
      ((2*C*Cm*W/B)*min N₁ ((L : ℝ)^i*N₂)) + B^(-M)*(2*C*Cm*W*N₁)) := by
        gcongr
    _ = _ := by
      field_simp [show B ≠ 0 by linarith, hs.ne', hSqrt.ne']
      linear_combination
        W * (L : ℝ)^i * min N₁ ((L : ℝ)^i*N₂) * Real.sq_sqrt (by linarith : 0 ≤ B)

/-- The fixed-parameter return estimate supplied by PointReturn. -/
abbrev ReturnAt {n L J i : ℕ} (T : ℕ → ℕ) [∀ k, NeZero (T k)]
    (g : ℕ → StepGrid) (b B : ℕ → ℝ) (β : ℝ) (p : ℝ≥0) (M Cr s : ℝ)
    (hi : i < J) : Prop :=
  let X := rectChain T T
  let ν := X.locHistoryLaw (n := n) g b β J
  let μ := torusLaw β (T 0) (T 0) n
  let Q := square (0 : Site (T 0) (T 0)) (L^J)
  ∀ (U : X.LocHistory J n → X.Grp i → Amb n) (f : X.LocHistory J n → ℝ)
    (u : X.Grp i → ℝ), X.IsLocFuture i U → X.IsLocFuture i f → MemLp f 2 ν →
    (∀ h y, ‖U h y‖ ≤ u y) →
    (∀ y, u y ≠ 0 → ∃ z ∈ pointMiddle (0 : Site (T 0) (T 0)) (L^J), siteMaxDist
      ((X.per 0).proj ((L ^ i : ℤ) • (X.per i).lift y)) z ≤
          11 * L ^ i * spinRadius 1 (b i)) →
    (∀ᵐ h ∂ν, SpinWeakDivergence (pointInputLaw X g b β i h)
      (fun q => U (Function.update h ⟨i, by omega⟩ q))
      (fun q => f (Function.update h ⟨i, by omega⟩ q))) →
    eLpNorm (pointDual β s Q (scalarSource (X.liftHat g b f))) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (Cr * ((L : ℝ)^i * (B i).sqrt / s *
        (∑ y, (u y)^2).sqrt + (B i)^(-M) * ∑ y, |u y|))

/-- Return of a grouped defect and its residual, as two scalar microscopic sources.
The pointwise weak divergence hypothesis is precisely the one in PointReturn. -/
private theorem stage_raw {n l L j J : ℕ} {T : ℕ → ℕ} [∀ k, NeZero (T k)]
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ} {D : SpinPredictionData n l g b 0}
    {p : ℝ≥0} {M A C Cr Cm : ℝ} (H : Comparison (L := L) (j := j) (J := J)
      T g b B β D p M A C Cr Cm)
    (i : Fin j) (a : Fin l → Fin n) (s : ℝ) (_hs : 0 < s)
    (c w : pointMiddle (0 : Site 0 0) (L^J) → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ x, |w x| ≤ W*|c x|)
    (hcont : ∀ x : pointMiddle (0 : Site 0 0) (L^J),
      Continuous (difference (X := rectChain T T) D i (Bg.centeredSite x.1) a))
    (hreturn : ReturnAt (n := n) (L := L) (i := (i : ℕ)) (J := J)
      T g b B β p M Cr s (i.isLt.trans H.hjJ)) :
    let X := rectChain T T
    let ν := X.locHistoryLaw (n := n) g b β J
    let μ := torusLaw β (T 0) (T 0) n
    let Q := square (0 : Site (T 0) (T 0)) (L^J)
    let N₁ := ∑ x, |c x|
    open Classical in
    let x := fun z : pointMiddle (0 : Site 0 0) (L^J) => Bg.centeredSite z.1
    let S : Set (X.Grp i) := {y | ∃ z, ∃ v ∈ spinWindow (ancestor g 0 (x z) i)
      (6 * spinRadius 1 (b i)), (X.per i).proj v = y}
    let o := fun z => (X.per i).proj (ancestor g 0 (x z) i)
    let u := fun y => if y ∈ S then C * spinNoise (b i)^2 * W *
      ∑ z, |c z| * spinDecay ((X.per i).dist y (o z)) else 0
    ∃ (f e : X.LocHistory J n → ℝ),
      Measurable f ∧ MemLp f 2 ν ∧ SpinLpLe ν p e (C * W * (b i)^(-M) * N₁) ∧
      (∀ h, f h + e h = ∑ x, w x * difference (X := X)
        D i (Bg.centeredSite x.1) a (h ⟨i, by have := H.hjJ; omega⟩,
          h ⟨i+1, by have := H.hjJ; omega⟩)) ∧
      eLpNorm (pointDual β s Q (scalarSource (X.liftHat g b f))) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (Cr * ((L : ℝ)^(i:ℕ) * (B i).sqrt / s *
          (∑ y, (u y)^2).sqrt + (B i)^(-M) * ∑ y, |u y|)) := by
  classical
  intro X ν μ Q N₁ x S o u
  obtain ⟨Ag, hreg⟩ := H.regular
  have hi : (i : ℕ) < J := i.isLt.trans H.hjJ
  have hlocal := fun z => H.localError i i.isLt (x z)
  obtain ⟨U,f,e,hU,hf,hfL,he,hfield,hweak,heq⟩ := group_defects D a x c w
    H.hmoment H.hC.le hW hw hlocal hcont H.hn H.compat hreg hi
  have hco : ∀ y, u y ≠ 0 → ∃ z ∈ pointMiddle (0 : Site (T 0) (T 0)) (L^J),
      siteMaxDist ((X.per 0).proj ((L^(i:ℕ) : ℤ) • (X.per i).lift y)) z ≤
        11*L^(i:ℕ)*spinRadius 1 (b i) := by
    intro y hy
    have hS : y ∈ S := by by_contra h; simp [u,h] at hy
    obtain ⟨z,v,hv,hy'⟩ := hS
    obtain ⟨φ,rfl⟩ := H.grid
    exact support_collar φ (by have := H.hL; omega) H.compat hi.le _ _
      (radius_positive (H.strength i i.isLt.le).2.1) z y v hv hy'
  have hfield' : ∀ h y, ‖U h y‖ ≤ u y := by
    intro h y
    simpa only [u, S, o, Set.mem_ofPred_eq] using hfield h y
  have hweak' : ∀ᵐ h : X.LocHistory J n ∂ν,
      SpinWeakDivergence (pointInputLaw X g b β i h)
        (fun q => U (Function.update h ⟨i, by omega⟩ q))
        (fun q => f (Function.update h ⟨i, by omega⟩ q)) :=
    Filter.Eventually.of_forall hweak
  have hret := hreturn U f u hU hf hfL hfield' hco hweak'
  exact ⟨f,e,hf.1,hfL,he,heq,hret⟩

theorem stage {n l L j J : ℕ} {T : ℕ → ℕ} [∀ k, NeZero (T k)]
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ} {D : SpinPredictionData n l g b 0}
    {p : ℝ≥0} {M A C Cr Cm : ℝ} (H : Comparison (L := L) (j := j) (J := J)
      T g b B β D p M A C Cr Cm)
    (i : Fin j) (a : Fin l → Fin n) (s : ℝ) (hs : 0 < s)
    (c w : pointMiddle (0 : Site 0 0) (L^J) → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ x, |w x| ≤ W*|c x|)
    (hcont : ∀ x : pointMiddle (0 : Site 0 0) (L^J),
      Continuous (difference (X := rectChain T T) D i (Bg.centeredSite x.1) a))
    (hreturn : ReturnAt (n := n) (L := L) (i := (i : ℕ)) (J := J)
      T g b B β p M Cr s (i.isLt.trans H.hjJ)) :
    let X := rectChain T T
    let ν := X.locHistoryLaw (n := n) g b β J
    let μ := torusLaw β (T 0) (T 0) n
    let Q := square (0 : Site (T 0) (T 0)) (L^J)
    let N₁ := ∑ x, |c x|
    let N₂ := Real.sqrt (∑ x, (c x)^2)
    ∃ (f e : X.LocHistory J n → ℝ),
      Measurable f ∧ Measurable e ∧ MemLp f 2 ν ∧ MemLp e 2 ν ∧
      (∀ h, f h + e h = ∑ x, w x * difference (X := X)
        D i (Bg.centeredSite x.1) a (h ⟨i, by have := H.hjJ; omega⟩,
          h ⟨i+1, by have := H.hjJ; omega⟩)) ∧
      eLpNorm (pointDual β s Q (scalarSource (X.liftHat g b f))) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (2*C*Cm*Cr*W *
          ((L : ℝ)^(i:ℕ) / (s*(B i).sqrt) * min N₁ ((L : ℝ)^(i:ℕ)*N₂) + (B i)^(-M)*N₁)) ∧
      eLpNorm (pointDual β s Q (scalarSource (X.liftHat g b e))) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (C * W * (b i)^(-M) * N₁) := by
  classical
  intro X ν μ Q N₁ N₂
  obtain ⟨Ag,hreg⟩ := H.regular
  have hi : (i : ℕ) < J := i.isLt.trans H.hjJ
  let x := fun z : pointMiddle (0 : Site 0 0) (L^J) => Bg.centeredSite z.1
  let S : Set (X.Grp i) := {y | ∃ z, ∃ v ∈ spinWindow (ancestor g 0 (x z) i)
    (6 * spinRadius 1 (b i)), (X.per i).proj v = y}
  let o := fun z => (X.per i).proj (ancestor g 0 (x z) i)
  let u := fun y => if y ∈ S then C * spinNoise (b i)^2 * W *
    ∑ z, |c z| * spinDecay ((X.per i).dist y (o z)) else 0
  obtain ⟨f,e,hf,hfL,he,heq,hret⟩ := stage_raw H i a s hs c w W hW hw hcont hreturn
  obtain ⟨_,hu₂,hu₁⟩ := masked_weights (X.per i) o c S (C*spinNoise (b i)^2*W) Cm
    (mul_nonneg (mul_nonneg H.hC.le (sq_nonneg _)) hW) (zero_le_one.trans H.hCm)
    (H.row i i.isLt.le) (H.col i i.isLt.le)
  let Γ := fun y => ∑ z, @ite ℝ (o z = y) (Classical.propDecidable _) |c z| 0
  have hcount : Real.sqrt (∑ y, (Γ y)^2) ≤
      min N₁ ((L : ℝ)^(i:ℕ)*N₂) := by
    obtain ⟨φ,hg⟩ := H.grid
    exact ancestor_count_grid (L := L) (i := (i : ℕ)) hg (by have := H.hL; omega)
      H.compat hi.le x (middle_lattice_inj H.side) c
  have hu₂' : (∑ y, (u y)^2).sqrt ≤
      C*spinNoise (b i)^2*W*Cm*(∑ y, (Γ y)^2).sqrt := by
    simpa only [u, Γ] using hu₂
  have hu₁' : (∑ y, |u y|) ≤ C*spinNoise (b i)^2*W*Cm*N₁ := by
    simpa only [u,N₁] using hu₁
  have hbound := return_numeric H.hC H.hCr H.hCm hW hs
    (H.strength i i.isLt.le) (L := L) (i := i) (N₁ := N₁) (N₂ := N₂)
    (by dsimp [N₁]; positivity) (by dsimp [N₂]; positivity) hu₂' hu₁' hcount
    (Real.sqrt_nonneg _) (M := M)
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n H.hn g Ag b β J X
    H.compat hreg).1
  have heLp : MemLp e (p : ℝ≥0∞) ν := he.2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨f,e,hf,he.1.measurable,hfL,heLp.mono_exponent (by exact_mod_cast H.hmoment),
    heq,hret.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · exact hbound
  · have hpr : (p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by simp
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast H.hmoment
    have hhat := Tools.liftHat_memLp X g b Ag (by have := H.hn; omega : 2 ≤ n) β hreg p
      (by linarith) e (by rwa [← hpr])
    have hm := CostLabelOne.measurable_liftHat X g b Ag (by have := H.hn; omega : 2 ≤ n) β hreg
      e he.1.measurable
    rw [LocReflectionProof.rectangular_marginal_zero T T g b β
      (by have := H.hn; omega : 0 < n)] at hhat
    rw [hpr]
    exact (scalar_error H.hn H.hR H.hβ hs hp Q _ hm hhat.1).trans
      (hhat.2.trans (by simpa only [← hpr] using he.2))

end

end SigmaModel.PointDyadic









