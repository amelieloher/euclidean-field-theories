module

public import SigmaModel.Statements.Spin.Prediction
/-! Tests produced by one sequence of auxiliary laws are translates of each
other, the test at `x + up m Z` is the test at `x` shifted by `Z` cells of depth `m`
(L5173–L5177). -/
public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel.MobRadialTranslation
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

/-- The window about `o + Z` is the shifted window. -/
@[expose] def windowShift (o Z : Lattice) (r : ℕ) : spinWindow o r ≃ spinWindow (o + Z) r where
  toFun y := ⟨y.1 + Z, by
    have := y.2
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply] at this ⊢
    intro μ; have := this μ; omega⟩
  invFun y := ⟨y.1 - Z, by
    have := y.2
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc,
      Pi.add_apply, Pi.sub_apply] at this ⊢
    intro μ; have := this μ; omega⟩
  left_inv y := by simp
  right_inv y := by simp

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
    simp [windowShift, h]
  unfold spinSharp
  simp only [hs, ht, EmbeddingLike.apply_eq_iff_eq]
  congr 2
  rw [← (windowShift o Z r).sum_comp]
  simp only [hs]

theorem linear_up {n l : ℕ} {o Z : Lattice} {r : ℕ} (O : spinWindow o r)
    (s : ℝ) (p p' : Lattice → ℝ)
    (h : ∀ y, p' (y + Z) = p y) (q : Lattice → Amb n) :
    spinLinear l (spinSharp (windowShift o Z r O) s p') (fun y => q y.1) =
      spinLinear l (spinSharp O s p) (fun y => q (y.1 + Z)) := by
  unfold spinLinear
  rw [← (windowShift o Z r).sum_comp]
  simp only [sharp_up O s p p' h]
  rfl

theorem bonds_up (o Z : Lattice) (r : ℕ) (e : spinWindow o r × spinWindow o r) :
    (windowShift o Z r e.1, windowShift o Z r e.2) ∈ spinBonds (spinWindow (o + Z) r) ↔
      e ∈ spinBonds (spinWindow o r) := by
  simp only [spinBonds, Finset.mem_filter, Finset.mem_univ, true_and, windowShift, Equiv.coe_fn_mk]
  refine exists_congr fun μ => ?_
  rw [add_right_comm, add_left_inj]

theorem good_up {n : ℕ} (o Z : Lattice) (r : ℕ) (b a : ℝ) (q : Config Lattice n) :
    spinGood b a (fun y : spinWindow (o + Z) r => q y.1) ↔
      spinGood b a (fun y : spinWindow o r => q (y.1 + Z)) := by
  unfold spinGood
  rw [← ((windowShift o Z r).prodCongr (windowShift o Z r)).forall_congr_right]
  refine forall_congr' fun e => ?_
  exact imp_congr (bonds_up o Z r e) Iff.rfl

theorem cutoff_up {n : ℕ} (o Z : Lattice) (r : ℕ) (χ : ℝ → ℝ) (b : ℝ) (q : Lattice → Amb n) :
    spinChordCutoff χ b (fun y : spinWindow (o + Z) r => q y.1) =
      spinChordCutoff χ b (fun y : spinWindow o r => q (y.1 + Z)) := by
  unfold spinChordCutoff
  symm
  refine Finset.prod_equiv ((windowShift o Z r).prodCongr (windowShift o Z r))
    (fun e => (bonds_up o Z r e).symm) fun e _ => rfl

/-- One prediction of translated tests. -/
theorem predictOn_up {L r n : ℕ} [NeZero L] (A : SpinAuxiliary L r n)
    {g : StepGrid} (hg : g.IsLawful)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (o O Z : Lattice) (R R' : ℕ)
    (F : (spinWindow o R → Amb n) → E) (F' : (spinWindow (o + g.mat *ᵥ Z) R → Amb n) → E)
    (hF : ∀ q : Config Lattice n, F' (fun y => q y.1) = F (fun y => q (y.1 + g.mat *ᵥ Z)))
    (Y : spinWindow O R') (q : Config Lattice n) :
    A.predictOn g (o + g.mat *ᵥ Z) (windowShift O Z R' Y) F' (fun y => q y.1) =
      A.predictOn g o Y F (fun y => q (y.1 + Z)) := by
  unfold SpinAuxiliary.predictOn
  dsimp only
  have h1 : (fun q : Config ((spinAux L r).Grp 0) n => F' (fun x =>
      q (((spinAux L r).per 0).proj (x.1 - g.mat *ᵥ g.index (o + g.mat *ᵥ Z))))) =
      fun q => F (fun x => q (((spinAux L r).per 0).proj (x.1 - g.mat *ᵥ g.index o))) := by
    funext q
    rw [hF fun x => q (((spinAux L r).per 0).proj (x - g.mat *ᵥ g.index (o + g.mat *ᵥ Z)))]
    simp only [hg.index_add, Matrix.mulVec_add, add_sub_add_right_eq_sub]
  rw [h1]
  congr 1
  funext y
  have hy : (g.index (o + g.mat *ᵥ Z) + ((spinAux L r).per 1).lift y ∈ spinWindow (O + Z) R') ↔
      g.index o + ((spinAux L r).per 1).lift y ∈ spinWindow O R' := by
    rw [hg.index_add, add_right_comm]
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply]
    exact forall_congr' fun μ => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  by_cases h : g.index o + ((spinAux L r).per 1).lift y ∈ spinWindow O R'
  · rw [dite_eq_left (hy.2 h), dite_eq_left h, hg.index_add, add_right_comm]
  · rw [dite_eq_right (fun h' => h (hy.1 h')), dite_eq_right h]
    rfl

theorem combine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P P' : Prop} [Decidable P]
    [Decidable P'] (h : P' ↔ P) {G G' Q Q' : E} {c c' a a' : ℝ} (hG : G' = G) (hQ : Q' = Q)
    (hc : c' = c) (ha : a' = a) :
    G' + (if P' then c' • (a'⁻¹ • Q' - G') else 0) = G + (if P then c • (a⁻¹ • Q - G) else 0) := by
  subst hG hQ hc ha
  simp only [h]

/-- **Translates.** `hC` is `ObsFold.cov_translate` for a free tower on regular grids. -/
theorem tests_translate {n l k L : ℕ} [NeZero L] {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (hg : ∀ i, (g i).IsLawful) {C : ℕ → Lattice → Lattice → ℝ}
    (hC : ∀ i Z x y, C i (x + (g i).mat *ᵥ Z) (y + (g i).mat *ᵥ Z) = C i x y)
    (hH : ∃ e : Sph n, harmonic l (e : Amb n) ≠ 0)
    (D : SpinPredictionData n l g b k) (aux : ∀ m : ℕ, SpinAuxiliary L (spinRadius 1 (b (k + m))) n)
    (h0 : ∀ x (q : Config (spinPredWindow g b k 0 x) n) (y : spinPredWindow g b k 0 x), y.1 = x →
      D.test 0 x (Bg.ambientConfig q) = harmonic l (q y : Amb n))
    (T : ℕ) (h : ∀ m < T, SpinNextTest C D aux m) :
    ∀ m ≤ T, ∀ (x Z : Lattice) (q : Config Lattice n),
      D.test m (x + up g k m Z) (fun y => q y.1) = D.test m x (fun y => q (y.1 + Z)) := by
  intro m
  induction m with
  | zero =>
    intro _ x Z q
    exact (h0 (x + Z) (fun y => q y.1) ⟨x + Z, spinWindow_centre _ _⟩ rfl).trans
      (h0 x (fun y => q (y.1 + Z)) ⟨x, spinWindow_centre _ _⟩ rfl).symm
  | succ m ih =>
    intro hm x Z q
    have ih := ih (by omega) x ((g (k + m)).mat *ᵥ Z)
    set x' := x + up g k (m + 1) Z with hx'
    have ha : ancestor g k x' m = ancestor g k x m + (g (k + m)).mat *ᵥ Z :=
      ancestor_up hg k m x _
    have ha' : ancestor g k x' (m + 1) = ancestor g k x (m + 1) + Z := ancestor_up hg k (m + 1) x Z
    let Y : spinPredWindow g b k (m + 1) x := ⟨_, spinWindow_centre _ _⟩
    let Y' : spinPredWindow g b k (m + 1) x' := ⟨_, spinWindow_centre _ _⟩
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
        have : W = windowShift _ Z _ Y := Subtype.ext hW
        rw [this]
        exact predictOn_up (aux m) (hg _) _ _ Z _ _ _ F' hF Y q
      exact key _ _ ha ha' _ ih Y' rfl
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
        have : W = windowShift _ Z _ Y := Subtype.ext hW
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
    refine (t2 fun y => q y.1).trans (Eq.trans ?_ (t1 fun y => q (y.1 + Z)).symm)
    have e1 : spinPredLinear l g C b k (m + 1) x' Y' (Bg.ambientConfig fun y => q y.1) =
        spinPredLinear l g C b k (m + 1) x Y (Bg.ambientConfig fun y => q (y.1 + Z)) := hlin
    have e2 : spinChordCutoff (Bg.descendingCutoff 1 2) (b (k + m + 1))
        (Bg.ambientConfig fun y : spinPredWindow g b k (m + 1) x' => q y.1) =
        spinChordCutoff (Bg.descendingCutoff 1 2) (b (k + m + 1))
        (Bg.ambientConfig fun y : spinPredWindow g b k (m + 1) x => q (y.1 + Z)) := hcut
    classical exact combine hgood e1 (hp q) e2 hfac
/-- A shift by one cell at the next level also preserves the alignment factor. -/
theorem factors_translate {n l k L : ℕ} [NeZero L] {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (hg : ∀ i, (g i).IsLawful) {C : ℕ → Lattice → Lattice → ℝ}
    (hC : ∀ i Z x y, C i (x + (g i).mat *ᵥ Z) (y + (g i).mat *ᵥ Z) = C i x y)
    (hH : ∃ e : Sph n, harmonic l (e : Amb n) ≠ 0)
    (D : SpinPredictionData n l g b k)
    (aux : ∀ m : ℕ, SpinAuxiliary L (spinRadius 1 (b (k + m))) n)
    (h0 : ∀ x (q : Config (spinPredWindow g b k 0 x) n)
      (y : spinPredWindow g b k 0 x), y.1 = x →
        D.test 0 x (Bg.ambientConfig q) = harmonic l (q y : Amb n))
    (T : ℕ) (h : ∀ m < T, SpinNextTest C D aux m) :
    ∀ m < T, ∀ (x Z : Lattice), D.factor m (x + up g k (m+1) Z) = D.factor m x := by
  intro m hm x Z
  let x' := x + up g k (m+1) Z
  let O := ancestor g k x (m+1)
  let o := ancestor g k x m
  let Y : spinPredWindow g b k (m+1) x := ⟨O, spinWindow_centre _ _⟩
  let Y' : spinPredWindow g b k (m+1) x' := ⟨_, spinWindow_centre _ _⟩
  have ha : ancestor g k x' m = o + (g (k+m)).mat *ᵥ Z := ancestor_up hg k m x _
  have ha' : ancestor g k x' (m+1) = O + Z := ancestor_up hg k (m+1) x Z
  obtain ⟨e, he⟩ := hH
  have hF := tests_translate hg hC ⟨e, he⟩ D aux h0 T h m hm.le x ((g (k+m)).mat *ᵥ Z)
  have key :
      ∀ (o' O' : Lattice) (ho : o' = o + (g (k+m)).mat *ᵥ Z)
        (hO : O' = O + Z)
        (F' : (spinWindow o' (spinRadius 1 (b (k + m))) → Amb n) → Tensor n l)
        (_ : ∀ q : Config Lattice n, F' (fun y => q y.1) =
          D.test m x (fun y => q (y.1 + (g (k + m)).mat *ᵥ Z)))
        (W : spinWindow O' (spinRadius 1 (b (k + (m + 1))))) (_ : W.1 = O'),
        (aux m).predictOn (g (k + m)) o' W F' (fun _ => e) =
          (aux m).predictOn (g (k + m)) o Y (D.test m x) (fun _ => e) := by
    intro o' O' ho hO F' hf W hW
    subst ho hO
    have hWy : W = windowShift O Z _ Y := Subtype.ext hW
    rw [hWy]
    exact predictOn_up (aux m) (hg _) _ _ Z _ _ _ F' hf Y (fun _ => e)
  have hp := key _ _ ha ha' (D.test m x') hF Y' rfl
  obtain ⟨h1, _⟩ := h m hm x Y rfl
  obtain ⟨h2, _⟩ := h m hm x' Y' rfl
  have heq := (h2 e).symm.trans (hp.trans (h1 e))
  exact smul_left_injective ℝ he heq

/-- The product of alignment factors is invariant under translations at its terminal depth. -/
theorem amplitude_translate {n l k L T : ℕ} [NeZero L] {φ : ℝ → ℝ} {b : ℕ → ℝ}
    {g : ℕ → StepGrid} (hg : ∀ i, (g i).IsLawful)
    (hg' : g = fun _ => ordinaryGrid φ L) {C : ℕ → Lattice → Lattice → ℝ}
    (hC : ∀ i Z x y, C i (x + (g i).mat *ᵥ Z) (y + (g i).mat *ᵥ Z) = C i x y)
    (hH : ∃ e : Sph n, harmonic l (e : Amb n) ≠ 0)
    (D : SpinPredictionData n l g b k)
    (aux : ∀ m : ℕ, SpinAuxiliary L (spinRadius 1 (b (k + m))) n)
    (h0 : ∀ x (q : Config (spinPredWindow g b k 0 x) n)
      (y : spinPredWindow g b k 0 x), y.1 = x →
        D.test 0 x (Bg.ambientConfig q) = harmonic l (q y : Amb n))
    (h : ∀ m < T, SpinNextTest C D aux m) (r : ℕ) (hr : r ≤ T) (x Z : Lattice) :
    D.amplitude r (x + ((L : ℤ)^r) • Z) = D.amplitude r x := by
  unfold SpinPredictionData.amplitude
  apply Finset.prod_congr rfl
  intro m hm
  have hm' : m < r := Finset.mem_range.mp hm
  let Z' := ((L : ℤ) ^ (r - (m+1))) • Z
  have hup : up g k (m+1) Z' = ((L : ℤ)^r) • Z := by
    rw [hg', up_ordinary, smul_smul, ← pow_add]
    congr 2
    omega
  rw [← hup]
  exact factors_translate hg hC hH D aux h0 T h m (hm'.trans_le hr) x Z'

end
end SigmaModel.MobRadialTranslation

