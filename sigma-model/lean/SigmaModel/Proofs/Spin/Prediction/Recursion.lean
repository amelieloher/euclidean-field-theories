module

public import SigmaModel.Proofs.Spin.Prediction.OneStep
public import SigmaModel.Proofs.Spin.Prediction.Predictor
public import SigmaModel.Proofs.Spin.Cutoff.Closed.SpinCutoff
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# The family of uncut continuations
L3522–L3533. Construct one family independently of the terminal level.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg SpinContraction
open scoped ENNReal

/-- A continuation before applying the chord cutoff. -/
structure Remainder {S : Finset Lattice} {n l : ℕ}
    (Y : S) (b J C₀ C₁ : ℝ) where
  val : (S → Amb n) → Tensor n l
  near : SpinTestNear b val
  equiv : SpinEquivariant val
  aligned : ∀ e : Sph n, val (fun _ => e) = 0
  full : spinSemi Y b J 6 val ≤ ENNReal.ofReal (C₀ * spinNoise b ^ 3)
  parallel : spinSemi Y b J 10 (spinParallel Y val) ≤ ENNReal.ofReal (C₁ * spinNoise b ^ 4)

@[expose] noncomputable def Remainder.zero {S : Finset Lattice} {n l : ℕ}
    (Y : S) (b J C₀ C₁ : ℝ) : Remainder (n := n) (l := l) Y b J C₀ C₁ where
  val := 0
  near := ⟨Set.univ, isOpen_univ, contDiff_const.contDiffOn, fun _ _ => Set.mem_univ _⟩
  equiv := by
    constructor
    · intro q
      exact (symTraceless n l).zero_mem
    · intro g q
      change 0 = tensorRotationIsometry g 0
      rw [map_zero]
  aligned := fun _ => rfl
  full := by
    unfold spinSemi
    simp
  parallel := by
    have he : spinParallel Y (0 : (S → Amb n) → Tensor n l) = 0 := by
      funext q
      simp [spinParallel]
    rw [he]
    unfold spinSemi
    simp

/-- Select the centre of a prediction window. -/
@[expose] def centre {g : ℕ → StepGrid} {b : ℕ → ℝ} (k m : ℕ) (x : Lattice) :
    spinPredWindow g b k m x :=
  ⟨ancestor g k x m, spinWindow_centre _ _⟩

@[expose] noncomputable def cutoffTest {S : Finset Lattice} {n l : ℕ} (b : ℝ)
    (G R : (S → Amb n) → Tensor n l) :
    (S → Amb n) → Tensor n l :=
  fun q => G q + spinChordCutoff (descendingCutoff 1 2) b q • R q

theorem cutoffTest_aligned {S : Finset Lattice} {n l : ℕ} {b : ℝ}
    {G R : (S → Amb n) → Tensor n l} (hG : ∀ e : Sph n, G (fun _ => e) = harmonic l e)
    (hR : ∀ e : Sph n, R (fun _ => e) = 0) :
    ∀ e : Sph n, cutoffTest b G R (fun _ => e) = harmonic l e := by
  intro e
  simp [cutoffTest, hG e, hR e]

theorem cutoffTest_equiv {S : Finset Lattice} {n l : ℕ} {b : ℝ}
    {G R : (S → Amb n) → Tensor n l} (hG : SpinEquivariant G) (hR : SpinEquivariant R) :
    SpinEquivariant (cutoffTest b G R) :=
  equiv_add_smul hG hR _ (fun g q => cutoff_rotation b q g)

theorem cutoffTest_next {S : Finset Lattice} {n l : ℕ} {b a : ℝ}
    {G R : (S → Amb n) → Tensor n l} {Q : Config S n → Tensor n l}
    (hb : 1 < b)
    (hR : ∀ V : Config S n, spinGood b 3 V →
      R (ambientConfig V) = a⁻¹ • Q V - G (ambientConfig V)) :
    open Classical in
    ∀ V : Config S n, cutoffTest b G R (ambientConfig V) = G (ambientConfig V) +
      (if spinGood b 3 V then spinChordCutoff (descendingCutoff 1 2) b (ambientConfig V) •
        (a⁻¹ • Q V - G (ambientConfig V)) else 0) := by
  classical
  intro V
  by_cases hV : spinGood b 3 V
  · simp [cutoffTest, hV, hR V hV]
  · simp [cutoffTest, hV, cutoff_bad hb V hV]

/-- The finite initial segment of eligible levels can be constructed in one recursion.
The continuation is extended by zero outside this segment. -/
theorem build_family {n l k L h : ℕ} [NeZero L] {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {J C₀ C₁ T : ℝ}
    (aux : ∀ m : ℕ, SpinAuxiliary L (spinRadius 1 (b (k + m))) n)
    (x : Lattice)
    (step : ∀ m < h, ∀ R : Remainder (n := n) (l := l) (centre (g := g) (b := b) k m x)
        (b (k+m)) J C₀ C₁,
      ∃ (a : ℝ) (R' : Remainder (n := n) (l := l) (centre (g := g) (b := b) k (m+1) x)
        (b (k+(m+1))) J C₀ C₁),
        let Y := centre (g := g) (b := b) k (m+1) x
        let F := cutoffTest (b (k+m)) (spinPredLinear l g C b k m x (centre k m x)) R.val
        let Q := (aux m).predictOn (g (k+m)) (ancestor g k x m) Y F
        (0 < a ∧ |a - (1 - spinEigenvalue n l * spinNoise (b (k+m)) ^ 2 *
          predVar g C k m x / 2)| ≤ T * spinNoise (b (k+m)) ^ 4) ∧
        (∀ e : Sph n, Q (fun _ => e) = a • harmonic l e) ∧
        ∀ V : Config (spinPredWindow g b k (m+1) x) n, spinGood (b (k+(m+1))) 3 V →
          R'.val (ambientConfig V) = a⁻¹ • Q V -
            spinPredLinear l g C b k (m+1) x Y (ambientConfig V)) :
    ∃ (r : ∀ m, Remainder (n := n) (l := l) (centre (g := g) (b := b) k m x)
          (b (k+m)) J C₀ C₁) (a : ℕ → ℝ),
      r 0 = Remainder.zero (centre k 0 x) (b (k+0)) J C₀ C₁ ∧
      ∀ m < h,
        let Y := centre (g := g) (b := b) k (m+1) x
        let F := cutoffTest (b (k+m)) (spinPredLinear l g C b k m x (centre k m x)) (r m).val
        let Q := (aux m).predictOn (g (k+m)) (ancestor g k x m) Y F
        (0 < a m ∧ |a m - (1 - spinEigenvalue n l * spinNoise (b (k+m)) ^ 2 *
          predVar g C k m x / 2)| ≤ T * spinNoise (b (k+m)) ^ 4) ∧
        (∀ e : Sph n, Q (fun _ => e) = a m • harmonic l e) ∧
        ∀ V : Config (spinPredWindow g b k (m+1) x) n, spinGood (b (k+(m+1))) 3 V →
          (r (m+1)).val (ambientConfig V) = (a m)⁻¹ • Q V -
            spinPredLinear l g C b k (m+1) x Y (ambientConfig V) := by
  classical
  let next m (R : Remainder (n := n) (l := l) (centre (g := g) (b := b) k m x)
      (b (k+m)) J C₀ C₁) :
      ℝ × Remainder (n := n) (l := l) (centre (g := g) (b := b) k (m+1) x)
        (b (k+(m+1))) J C₀ C₁ :=
    if hm : m < h then ⟨Classical.choose (step m hm R),
      Classical.choose (Classical.choose_spec (step m hm R))⟩
    else ⟨1, Remainder.zero _ _ _ _ _⟩
  let r : ∀ m, Remainder (n := n) (l := l) (centre (g := g) (b := b) k m x)
      (b (k+m)) J C₀ C₁ := fun m =>
    Nat.rec (Remainder.zero _ _ _ _ _) (fun t R => (next t R).2) m
  refine ⟨r, fun m => (next m (r m)).1, rfl, ?_⟩
  intro m hm
  have he := Classical.choose_spec (Classical.choose_spec (step m hm (r m)))
  change _ ∧ _ ∧ ∀ V, _ → (next m (r m)).2.val (ambientConfig V) = _
  simpa only [next, dite_eq_left hm] using he

/-- One step using the two analytic continuation estimates. -/
theorem local_step {n l L : ℕ} [NeZero L] {b b' J C₀ C₁ Cc Cs H T : ℝ}
    (hn : 3 ≤ n) (hb : 1 < b) (hb' : 1 < b') (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hCc : 0 < Cc) (hCs : 0 < Cs) (hH : 0 < H)
    (hT : Cc * (C₁ + C₀) + Cs ≤ T)
    (D : SpinAuxiliary L (spinRadius 1 b) n) (grid : StepGrid)
    (o : Lattice) (p p' : Lattice → ℝ) (_hpm : HasSum p 1) (hp'm : HasSum p' 1)
    (alin : ℝ) (hfloor : 4 / 5 ≤ alin - T * spinNoise b ^ 4)
    (harith : ∀ a : ℝ, 4 / 5 ≤ a →
      (C₀ / 3 * spinNoise b ^ 3 + Cs * spinNoise b ^ 3 +
        Cs * spinNoise b ^ 4 * (H * spinNoise b')) / a ≤ C₀ * spinNoise b' ^ 3 ∧
      ((C₁ / 3 + Cc * C₀) * spinNoise b ^ 4 + Cs * spinNoise b ^ 4 +
        Cs * spinNoise b ^ 4 * (H * spinNoise b')) / a ≤ C₁ * spinNoise b' ^ 4)
    (hσ : 0 < D.σ) (hgD : 0 ≤ spinNoise D.b) (hsmall : spinNoise D.b * (2*D.σ^20) < 1)
    (x : spinWindow o (spinRadius 1 b)) (Y : spinWindow (grid.index o) (spinRadius 1 b'))
    (R : Remainder (n := n) (l := l) x b J C₀ C₁)
    (hcut : SpinCOne (fun q => spinChordCutoff (descendingCutoff 1 2) b q • R.val q))
    (hGd : ∀ q : Config (spinWindow (grid.index o) (spinRadius 1 b')) n, ∀ v,
      SpinVelocity Y b' q v →
        ‖fderiv ℝ (spinLinear l (spinSharp Y (spinRadius 1 b') p')) (ambientConfig q) v‖ ≤
          H * spinNoise b')
    (hc : let G' := spinLinear (n := n) l (spinSharp Y (spinRadius 1 b') p')
      let f₀ := fun q => spinChordCutoff (descendingCutoff 1 2) b q • R.val q
      let Q := D.predictOn grid o Y f₀
      let N := spinSemi x b J 6 R.val
      let N₁ := spinSemi x b J 10 (spinParallel x R.val)
      ∃ (a : ℝ) (U : (spinWindow (grid.index o) (spinRadius 1 b') → Amb n) → Tensor n l),
        (∀ e : Sph n, Q (fun _ => e) = a • harmonic l e) ∧
        SpinTestNear b' U ∧ SpinEquivariant U ∧
        (∀ V : Config (spinWindow (grid.index o) (spinRadius 1 b')) n, spinGood b' 3 V →
          U (ambientConfig V) = Q V - a • G' (ambientConfig V)) ∧
        ENNReal.ofReal |a| ≤ ENNReal.ofReal Cc * (N₁ + ENNReal.ofReal (spinNoise b) * N) ∧
        spinSemi Y b' J 6 U ≤ N / 3 ∧ spinSemi Y b' J 10 (spinParallel Y U) ≤
          N₁ / 3 + ENNReal.ofReal (Cc * spinNoise b) * N)
    (hs : let G := spinLinear (n := n) l (spinSharp x (spinRadius 1 b) p)
      let G' := spinLinear (n := n) l (spinSharp Y (spinRadius 1 b') p')
      ∃ E : (spinWindow (grid.index o) (spinRadius 1 b') → Amb n) → Tensor n l,
        SpinTestNear b' E ∧ SpinEquivariant E ∧
        (∀ V : Config (spinWindow (grid.index o) (spinRadius 1 b')) n, spinGood b' 3 V →
          E (ambientConfig V) = D.predictOn grid o Y G V - alin • G' (ambientConfig V)) ∧
        ∀ V : Config (spinWindow (grid.index o) (spinRadius 1 b')) n, spinGood b' 3 V →
          let W := spinSize Y b' J V
          let V₀ := ambientConfig V
          (ENNReal.ofReal ‖E V₀‖ +
            ENNReal.ofReal (|spinParallel Y E V₀| / spinNoise b)) / W^6 +
            spinSemi Y b' J 6 E +
            spinSemi Y b' J 6 (spinParallel Y E) / ENNReal.ofReal (spinNoise b) ≤
              ENNReal.ofReal (Cs * spinNoise b ^ 3)) :
    ∃ (a : ℝ) (R' : Remainder (n := n) (l := l) Y b' J C₀ C₁),
      let G := spinLinear (n := n) l (spinSharp x (spinRadius 1 b) p)
      let G' := spinLinear (n := n) l (spinSharp Y (spinRadius 1 b') p')
      let F := cutoffTest b G R.val
      let Q := D.predictOn grid o Y F
      (0 < a ∧ |a - alin| ≤ T * spinNoise b ^ 4) ∧
      (∀ e : Sph n, Q (fun _ => e) = a • harmonic l e) ∧
      ∀ V : Config (spinWindow (grid.index o) (spinRadius 1 b')) n, spinGood b' 3 V →
        R'.val (ambientConfig V) = a⁻¹ • Q V - G' (ambientConfig V) := by
  let G := spinLinear (n := n) l (spinSharp x (spinRadius 1 b) p)
  let G' := spinLinear (n := n) l (spinSharp Y (spinRadius 1 b') p')
  let F := cutoffTest b G R.val
  let f₀ := fun q => spinChordCutoff (descendingCutoff 1 2) b q • R.val q
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hg' : 0 < spinNoise b' := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hn₂ : 2 ≤ n := by omega
  have hG : ContDiff ℝ 1 G := spinLinear_smooth hn₂ _
  have hG' : ContDiff ℝ 1 G' := spinLinear_smooth hn₂ _
  have hG'a : ∀ e : Sph n, G' (fun _ => e) = harmonic l e :=
    aligned_linear _ (SpinLinearBounds.sharp_mass _ _ hp'm)
  obtain ⟨r, U, haU, hU, heU, hUr, hr, hU₆, hU₁₀⟩ := hc
  obtain ⟨E, hE, heE, hEr, hEs⟩ := hs
  have hUa (e : Sph n) : U (fun _ => e) = 0 := by
    have h := hUr (fun _ => e) (aligned_good b' e)
    change U (fun _ => e) = D.predictOn grid o Y f₀ (fun _ => e) - r • G' (fun _ => e) at h
    rw [haU, hG'a, sub_self] at h
    exact h
  obtain ⟨hr', hU₆', hU₁₀'⟩ := centred_real_bounds hg hC₀.le hC₁.le hCc.le
    x Y R.val U r R.full R.parallel hr hU₆ hU₁₀
  obtain ⟨η, ha, haerr, hη, hnear, heq, halign, h₆, h₁₀⟩ :=
    combine_step hn₂ hg hg' hC₀ hC₁ hCc hCs hH hT hfloor harith
      Y U E G' hU heU hE heE hG' (spinLinear_equivariant hn₂ _) hG'a hUa hr'
      hU₆' hU₁₀' hGd hEs
  let a := alin + r + η
  let R' : Remainder (n := n) (l := l) Y b' J C₀ C₁ :=
    ⟨fun q => a⁻¹ • (U q + E q - η • G' q), hnear, heq, halign, h₆, h₁₀⟩
  have hadd (V : Config (spinWindow (grid.index o) (spinRadius 1 b')) n) :
      D.predictOn grid o Y F V = D.predictOn grid o Y G V + D.predictOn grid o Y f₀ V :=
    predictOn_add D grid o Y G f₀ ⟨Set.univ, isOpen_univ, hG.contDiffOn, fun _ => Set.mem_univ _⟩
      hcut hgD hσ hsmall V
  refine ⟨a, R', ⟨ha, haerr⟩, ?_, ?_⟩
  · intro e
    have h := hEr (fun _ => e) (aligned_good b' e)
    change E (fun _ => e) = D.predictOn grid o Y G (fun _ => e) - alin • G' (fun _ => e) at h
    rw [hη, hG'a] at h
    change D.predictOn grid o Y F (fun _ => e) = _
    rw [hadd, haU]
    have hQ : D.predictOn grid o Y G (fun _ => e) = alin • harmonic l e + η • harmonic l e := by
      rw [h]
      abel
    rw [hQ]
    dsimp only [a]
    rw [add_smul, add_smul]
    abel
  · intro V hV
    have hu := hUr V hV
    have he := hEr V hV
    have hQG : D.predictOn grid o Y G V = alin • G' (ambientConfig V) + E (ambientConfig V) := by
      rw [he]; abel
    have hQR : D.predictOn grid o Y f₀ V = r • G' (ambientConfig V) + U (ambientConfig V) := by
      rw [hu]; abel
    change R'.val (ambientConfig V) = a⁻¹ • D.predictOn grid o Y F V - G' (ambientConfig V)
    rw [hadd, hQG, hQR, normalization_identity (ne_of_gt ha) rfl]

end SigmaModel.SpinPredictionBounds




