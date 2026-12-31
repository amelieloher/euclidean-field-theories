module

public import SigmaModel.Proofs.Mob.RadialReduction.Translation
public import SigmaModel.Statements.Spin.Prediction

/-!
# Translation of the degree-one family
L5173–L5177. The microscopic tests and their amplitudes have the same
local translation rule.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped Matrix

noncomputable section

/-- `Z` cells of depth `m` in units of level `k`; on the ordinary grid `L ^ m • Z`. -/
def up (g : ℕ → StepGrid) (k : ℕ) : ℕ → Lattice → Lattice
  | 0, Z => Z
  | m + 1, Z => up g k m ((g (k + m)).mat *ᵥ Z)

theorem up_ordinary (φ : ℝ → ℝ) (L k m : ℕ) (Z : Lattice) :
    up (fun _ => ordinaryGrid φ L) k m Z = ((L : ℤ) ^ m) • Z := by
  induction m generalizing Z with
  | zero => simp [up]
  | succ m ih =>
    rw [up, ih]
    funext μ
    fin_cases μ <;> simp [ordinaryGrid, StepGrid.mat, dotProduct, Fin.sum_univ_two] <;> ring

theorem ancestor_up {g : ℕ → StepGrid} (hg : ∀ i, (g i).IsLawful) (k m : ℕ) (x Z : Lattice) :
    ancestor g k (x + up g k m Z) m = ancestor g k x m + Z := by
  induction m generalizing Z with
  | zero => rfl
  | succ m ih => rw [ancestor, up, ih, (hg _).index_add, ancestor]

theorem pred_up {g : StepGrid} {C : Lattice → Lattice → ℝ}
    (hC : ∀ Z x y, C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y) (Z x Y : Lattice) :
    g.pred C (x + g.mat *ᵥ Z) (Y + Z) = g.pred C x Y := by
  unfold StepGrid.pred
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mulVec_add, add_right_comm, hC]

theorem predChain_up {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    (hC : ∀ i Z x y, C i (x + (g i).mat *ᵥ Z) (y + (g i).mat *ᵥ Z) = C i x y) (k m : ℕ)
    (x Z y : Lattice) : predChain g C k m (x + up g k m Z) (y + Z) = predChain g C k m x y := by
  induction m generalizing Z y with
  | zero => simp [predChain, kerOne, up]
  | succ m ih =>
    unfold predChain kerMul
    rw [← (Equiv.addRight ((g (k + m)).mat *ᵥ Z)).tsum_eq]
    refine tsum_congr fun u => ?_
    simp only [Equiv.coe_addRight, up]
    rw [ih, pred_up (hC _)]

theorem sharp_up {o Z : Lattice} {r : ℕ} (O : spinWindow o r) (s : ℝ) (p p' : Lattice → ℝ)
    (h : ∀ y, p' (y + Z) = p y) (y : spinWindow o r) :
    spinSharp (windowShift o Z r O) s p' (windowShift o Z r y) = spinSharp O s p y := by
  have ht : (∑' z, p' z) = ∑' z, p z := by
    rw [← (Equiv.addRight Z).tsum_eq]
    exact tsum_congr h
  have hs (z : spinWindow o r) :
      (if euclNorm ((windowShift o Z r z).1 - (windowShift o Z r O).1) ≤ s / 10 then
        p' (windowShift o Z r z).1 else 0) =
        if euclNorm (z.1 - O.1) ≤ s / 10 then p z.1 else 0 := by
    simp [windowShift_val, h]
  unfold spinSharp
  simp only [hs, ht, EmbeddingLike.apply_eq_iff_eq]
  congr 2
  rw [← (windowShift o Z r).sum_comp]
  simp only [hs]

theorem linear_up {n l : ℕ} {o Z : Lattice} {r : ℕ} (O : spinWindow o r) (s : ℝ)
    (p p' : Lattice → ℝ)
    (h : ∀ y, p' (y + Z) = p y) (q : Lattice → Amb n) :
    spinLinear l (spinSharp (windowShift o Z r O) s p') (fun y => q y.1) =
      spinLinear l (spinSharp O s p) (fun y => q (y.1 + Z)) := by
  unfold spinLinear
  rw [← (windowShift o Z r).sum_comp]
  simp only [sharp_up O s p p' h,windowShift_val]

private theorem combine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P P' : Prop} [Decidable P]
    [Decidable P'] (h : P' ↔ P) {G G' Q Q' : E} {c c' a a' : ℝ} (hG : G' = G) (hQ : Q' = Q)
    (hc : c' = c) (ha : a' = a) :
    G' + (if P' then c' • (a'⁻¹ • Q' - G') else 0) = G + (if P then c • (a⁻¹ • Q - G) else 0) := by
  subst hG hQ hc ha
  simp only [h]

/-- **Translates.** `hC` is `ObsFold.cov_translate` for a free tower on regular grids. -/
theorem reference_translate {n l k L : ℕ} [NeZero L] {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (hg : ∀ i, (g i).IsLawful) {C : ℕ → Lattice → Lattice → ℝ}
    (hC : ∀ i Z x y, C i (x + (g i).mat *ᵥ Z) (y + (g i).mat *ᵥ Z) = C i x y)
    (hH : ∃ e : Sph n, harmonic l (e : Amb n) ≠ 0)
    (D : SpinPredictionData n l g b k) (aux : ∀ m : ℕ, SpinAuxiliary L (spinRadius 1 (b (k + m))) n)
    (h0 : ∀ x (q : Config (spinPredWindow g b k 0 x) n) (y : spinPredWindow g b k 0 x), y.1 = x →
      D.test 0 x (Bg.ambientConfig q) = harmonic l (q y : Amb n))
    (T : ℕ) (h : ∀ m < T, SpinNextTest C D aux m) :
    ∀ m ≤ T, ∀ (x Z : Lattice) (q : Config Lattice n),
      (D.test m (x + up g k m Z) (fun y => q y.1) = D.test m x (fun y => q (y.1 + Z))) ∧
        (∀ h < m, D.factor h (x + up g k m Z) = D.factor h x) := by
  intro m
  induction m with
  | zero =>
    intro _ x Z q
    refine ⟨?_,fun h hh => (Nat.not_lt_zero _ hh).elim⟩
    exact (h0 (x + Z) (fun y => q y.1) ⟨x + Z, spinWindow_centre _ _⟩ rfl).trans
      (h0 x (fun y => q (y.1 + Z)) ⟨x, spinWindow_centre _ _⟩ rfl).symm
  | succ m ih =>
    intro hm x Z q
    have ih := ih (by omega) x ((g (k + m)).mat *ᵥ Z)
    set x' := x + up g k (m + 1) Z with hx'
    have ha : ancestor g k x' m = ancestor g k x m + (g (k + m)).mat *ᵥ Z :=
      ancestor_up hg k m x _
    have ha' : ancestor g k x' (m + 1) = ancestor g k x (m + 1) + Z := ancestor_up hg k (m + 1) x Z
    let Y : spinWindow (ancestor g k x (m+1)) (spinRadius 1 (b (k+(m+1)))) :=
      ⟨_, spinWindow_centre _ _⟩
    let Y' : spinWindow (ancestor g k x' (m+1)) (spinRadius 1 (b (k+(m+1)))) :=
      ⟨_, spinWindow_centre _ _⟩
    have hp (q : Config Lattice n) :
        (aux m).predictOn (g (k + m)) (ancestor g k x' m) Y' (D.test m x')
        (fun y => q y.1) = (aux m).predictOn (g (k + m)) (ancestor g k x m) Y (D.test m x)
        (fun y => q (y.1 + Z)) := by
      have key : ∀ (o' O' : Lattice) (ho : o' = ancestor g k x m + (g (k + m)).mat *ᵥ Z)
          (hO : O' = ancestor g k x (m + 1) + Z)
          (F' : (spinWindow o' (spinRadius 1 (b (k + m))) → Amb n) → Tensor n l)
          (_ : ∀ q : Config Lattice n, F' (fun y => q y.1) =
            D.test m x (fun y => q (y.1 + (g (k + m)).mat *ᵥ Z)))
          (W : spinWindow O' (spinRadius 1 (b (k + (m + 1))))) (_ : W.1 = O'),
          (aux m).predictOn (g (k + m)) o' W F' (fun y => q y.1) =
            (aux m).predictOn (g (k + m)) (ancestor g k x m) Y (D.test m x)
              (fun y => q (y.1 + Z)) := by
        intro o' O' ho hO F' hF W hW
        subst ho hO
        have : W = windowShift _ Z _ Y := by
          apply Subtype.ext
          exact hW.trans (windowShift_val _ _ _ Y).symm
        rw [this]
        exact predictOn_up (aux m) (hg _) _ _ Z _ _ _ F' hF Y q
      exact key _ _ ha ha' _ (fun v => (ih v).1) Y' rfl
    obtain ⟨f1, t1⟩ := h m (by omega) x Y rfl
    obtain ⟨f2, t2⟩ := h m (by omega) x' Y' rfl
    have hfac : D.factor m x' = D.factor m x := by
      obtain ⟨e, he⟩ := hH
      have := (f2 e).symm.trans ((hp fun _ => e).trans (f1 e))
      exact smul_left_injective ℝ he this
    have hlin : spinPredLinear l g C b k (m + 1) x' Y' (fun y => (q y.1 : Amb n)) =
        spinPredLinear l g C b k (m + 1) x Y (fun y => (q (y.1 + Z) : Amb n)) := by
      have key : ∀ (O' : Lattice) (hO : O' = ancestor g k x (m + 1) + Z)
          (W : spinWindow O' (spinRadius 1 (b (k + (m + 1))))) (_ : W.1 = O'),
          spinLinear l (spinSharp W (spinRadius 1 (b (k + (m + 1)))) (predChain g C k (m + 1) x'))
            (fun y => (q y.1 : Amb n)) =
          spinPredLinear l g C b k (m + 1) x Y (fun y => (q (y.1 + Z) : Amb n)) := by
        intro O' hO W hW
        subst hO
        have : W = windowShift _ Z _ Y := by
          apply Subtype.ext
          exact hW.trans (windowShift_val _ _ _ Y).symm
        rw [this]
        exact linear_up Y _ _ _ (fun y => predChain_up hC k (m + 1) x Z y) fun y => (q y : Amb n)
      exact key _ ha' Y' rfl
    have hgood : spinGood (b (k + m + 1)) 3 (fun y : spinPredWindow g b k (m + 1) x' => q y.1) ↔
        spinGood (b (k + m + 1)) 3 (fun y : spinPredWindow g b k (m + 1) x => q (y.1 + Z)) := by
      unfold spinPredWindow
      rw [ha']
      exact good_up _ Z _ _ _ q
    have hcut : spinChordCutoff (Bg.descendingCutoff 1 2) (b (k + m + 1))
        (fun y : spinPredWindow g b k (m + 1) x' => (q y.1 : Amb n)) =
        spinChordCutoff (Bg.descendingCutoff 1 2) (b (k + m + 1))
        (fun y : spinPredWindow g b k (m + 1) x => (q (y.1 + Z) : Amb n)) := by
      unfold spinPredWindow
      rw [ha']
      exact cutoff_up _ Z _ _ _ fun y => (q y : Amb n)
    refine ⟨?_,?_⟩
    · refine (t2 fun y => q y.1).trans (Eq.trans ?_ (t1 fun y => q (y.1 + Z)).symm)
      have e1 : spinPredLinear l g C b k (m + 1) x' Y' (Bg.ambientConfig fun y => q y.1) =
          spinPredLinear l g C b k (m + 1) x Y (Bg.ambientConfig fun y => q (y.1 + Z)) := hlin
      have e2 : spinChordCutoff (Bg.descendingCutoff 1 2) (b (k + m + 1))
          (Bg.ambientConfig fun y : spinPredWindow g b k (m + 1) x' => q y.1) =
          spinChordCutoff (Bg.descendingCutoff 1 2) (b (k + m + 1))
          (Bg.ambientConfig fun y : spinPredWindow g b k (m + 1) x => q (y.1 + Z)) := hcut
      classical exact combine hgood e1 (hp q) e2 hfac
    · intro h hh
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hh) with he | he
      · subst h
        exact hfac
      · exact (ih q).2 h he


end

end SigmaModel.MobRadialReduction


