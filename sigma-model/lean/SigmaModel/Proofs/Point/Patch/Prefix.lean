module

public import SigmaModel.Statements.Point.Prediction

/-! # PointPredictionPrefix (L7611–L7616, L7629–L7636)

The Bayes integrals and moments through j read only the sides through j. -/

public section

open MeasureTheory
namespace SigmaModel.PointPatchPrefix
variable {n l : ℕ}

private theorem observe_heq (g : StepGrid) (b : ℝ) {a a' c c' : ℕ} [NeZero a] [NeZero a'] [NeZero c]
    [NeZero c'] (ha : a = a') (hc : c = c') {f : Config (Site a a) n → ℝ}
    {f' : Config (Site a' a') n → ℝ} (hf : HEq f f') :
    HEq (g.observe (Periods.square a a) (Periods.square c c) b f)
      (g.observe (Periods.square a' a') (Periods.square c' c') b f') := by
  subst ha hc; cases hf; rfl

variable (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (T T' : ℕ → ℕ) [∀ i, NeZero (T i)]
  [∀ i, NeZero (T' i)]

private theorem gibbs_heq (h : T 0 = T' 0) :
    HEq ((rectChain T T).gibbs (n := n) β) ((rectChain T' T').gibbs (n := n) β) := by
  have key : ∀ (a a' : ℕ) [NeZero a] [NeZero a'], a = a' →
      HEq (fun q : Config (Site a a) n => Real.exp (-periodEnergy (Periods.square a a).proj β q))
        (fun q : Config (Site a' a') n =>
          Real.exp (-periodEnergy (Periods.square a' a').proj β q)) := by
    intro a a' _ _ h; subst h; rfl
  exact key _ _ h

private theorem observed_heq (i : ℕ) (h : ∀ k ≤ i, T k = T' k) :
    HEq ((rectChain T T).observed (n := n) g b ((rectChain T T).gibbs β) i)
      ((rectChain T' T').observed (n := n) g b ((rectChain T' T').gibbs β) i) := by
  induction i with
  | zero => exact gibbs_heq β T T' (h 0 le_rfl)
  | succ i ih =>
    exact observe_heq (g i) (b i) (h i (by omega)) (h (i + 1) le_rfl)
      (ih fun k hk => h k (by omega))

private theorem part_eq (h : T 0 = T' 0) :
    periodPartition ((rectChain T T).per 0).proj n β =
      periodPartition ((rectChain T' T').per 0).proj n β := by
  have key : ∀ (a a' : ℕ) [NeZero a] [NeZero a'], a = a' →
      periodPartition (Periods.square a a).proj n β =
        periodPartition (Periods.square a' a').proj n β := by
    intro a a' _ _ h; subst h; rfl
  exact key _ _ h

private theorem density_heq (i : ℕ) (h : ∀ k ≤ i, T k = T' k) :
    HEq ((rectChain T T).locDensity (n := n) g b β i)
      ((rectChain T' T').locDensity (n := n) g b β i) := by
  have key : ∀ (a a' : ℕ) (_ : a = a') (f : Config (Site a a) n → ℝ)
      (f' : Config (Site a' a') n → ℝ) (_ : HEq f f') (z z' : ℝ) (_ : z = z'),
      HEq (fun q => f q / z) (fun q => f' q / z') := by
    rintro a _ rfl f _ ⟨⟩ z _ rfl; rfl
  exact key _ _ (h i le_rfl) _ _ (observed_heq g b β T T' i h) _ _
    (part_eq β T T' (h 0 (Nat.zero_le _)))

/-- The part of the moment condition at depth `m`, as a predicate on the data it reads. -/
private def Body (G : ℕ → Lattice → Lattice → ℝ) (B : ℕ → ℝ) (j : ℕ) (p : NNReal) (M A : ℝ)
    (D : SpinPredictionData n l g b 0) (m : ℕ) (x : Lattice) (a c : ℕ) [NeZero a] [NeZero c]
    (d₀ : Config (Site a a) n → ℝ) (d₁ : Config (Site c c) n → ℝ)
    (S : Config (Site a a) n → Tensor n l) : Prop :=
  let i := 0 + m
  let o := ancestor g 0 x m
  let T := Periods.square a a
  let F := D.eval T m x
  let E := fun q : Config (Site a a) n => harmonic l (q (T.proj o))
  let μ := (productUnif (Site a a) n).withDensity fun q => ENNReal.ofReal (d₀ q)
  let μ₁ := (productUnif (Site c c) n).withDensity fun q => ENNReal.ofReal (d₁ q)
  let tr := fun (q : Config (Site a a) n) (V : Config (Site c c) n) => ∏ Y, (g i).blockKernel (b i)
    (fun k => (q (T.siteOf (g i) (Periods.square c c) Y k) : Amb n)) (V Y)
  let below := fun V => (productUnif (Site a a) n).withDensity fun q =>
    ENNReal.ofReal (d₀ q * tr q V / d₁ V)
  let g₀ := spinNoise (b i)
  SpinLpLe μ p (F - E) (A * g₀) ∧
  SpinLpLe μ p (fun q => inner ℝ (F q) (E q) - 1) (A * g₀ ^ 2) ∧
  (∀ o' : spinPredWindow g b 0 m x, o'.1 = o →
    let G' := fun q => spinPredLinear (n := n) l g G b 0 m x o'
      (Bg.ambientConfig (spinRestrict T (spinPredWindow g b 0 m x) q))
    SpinLpLe μ p (F - G') (A * g₀ ^ 3) ∧
    SpinLpLe μ p (fun q => inner ℝ (F q - G' q) (E q)) (A * g₀ ^ 4)) ∧
  (m < j - 0 →
    SpinLpLe μ₁ p (fun V => ∫ q, (D.eval T m x q - D.factor m x •
      D.eval (Periods.square c c) (m + 1) x V) ∂below V) (A * (b i) ^ (-M))) ∧
  SpinLpLe μ p (fun V => (D.amplitude m x)⁻¹ • S V - F V) (A * (B i) ^ (1 - M))

private theorem moments_iff_body (G : ℕ → Lattice → Lattice → ℝ) (B : ℕ → ℝ) (j : ℕ) (p : NNReal)
    (M A : ℝ) (D : SpinPredictionData n l g b 0) :
    SpinPredictionMoments G B j β p M A (rectChain T T) D ↔
      ∀ m ≤ j - 0, ∀ x, Body g b G B j p M A D m x (T (0 + m)) (T (0 + m + 1))
        ((rectChain T T).locDensity g b β (0 + m)) ((rectChain T T).locDensity g b β (0 + m + 1))
        ((rectChain T T).spinBelowIter g b β 0
          (fun q => harmonic l (q (((rectChain T T).per 0).proj x))) m) := Iff.rfl

private theorem body_congr (G : ℕ → Lattice → Lattice → ℝ) (B : ℕ → ℝ) (j : ℕ)
    (p : NNReal) (M A : ℝ)
    (D : SpinPredictionData n l g b 0) (m : ℕ) (x : Lattice) {a a' c c' : ℕ} [NeZero a] [NeZero a']
    [NeZero c] [NeZero c'] (ha : a = a') {d₀ : Config (Site a a) n → ℝ}
    {d₀' : Config (Site a' a') n → ℝ} (h₀ : HEq d₀ d₀') {d₁ : Config (Site c c) n → ℝ}
    {d₁' : Config (Site c' c') n → ℝ} {S : Config (Site a a) n → Tensor n l}
    {S' : Config (Site a' a') n → Tensor n l} (hS : HEq S S')
    (h₁ : m < j → c = c' ∧ HEq d₁ d₁') :
    Body g b G B j p M A D m x a c d₀ d₁ S ↔ Body g b G B j p M A D m x a' c' d₀' d₁' S' := by
  subst ha; cases h₀; cases hS
  by_cases hm : m < j
  · obtain ⟨rfl, h⟩ := h₁ hm
    cases h; rfl
  · refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))
    exact ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩

/-- One backward kernel, as a function of the data it reads. -/
private noncomputable def belowStep (i : ℕ) (a c : ℕ) [NeZero a] [NeZero c]
    (d₀ : Config (Site a a) n → ℝ)
    (d₁ : Config (Site c c) n → ℝ) (S : Config (Site a a) n → Tensor n l) :
    Config (Site c c) n → Tensor n l := fun V =>
  ∫ q, S q ∂(productUnif (Site a a) n).withDensity fun q => ENNReal.ofReal
    (d₀ q * (∏ Y, (g i).blockKernel (b i) (fun k =>
      (q ((Periods.square a a).siteOf (g i) (Periods.square c c) Y k) : Amb n)) (V Y)) / d₁ V)

private theorem iter_heq (x : Lattice) (m : ℕ) (h : ∀ k ≤ m, T k = T' k) :
    HEq ((rectChain T T).spinBelowIter g b β 0
        (fun q : Config (Site (T 0) (T 0)) n =>
          (harmonic l (q ((Periods.square (T 0) (T 0)).proj x) : Amb n) : Tensor n l)) m)
      ((rectChain T' T').spinBelowIter g b β 0
        (fun q : Config (Site (T' 0) (T' 0)) n =>
          (harmonic l (q ((Periods.square (T' 0) (T' 0)).proj x) : Amb n) : Tensor n l)) m) := by
  induction m with
  | zero =>
    have key : ∀ (a a' : ℕ) [NeZero a] [NeZero a'], a = a' →
        HEq (fun q : Config (Site a a) n =>
            (harmonic l (q ((Periods.square a a).proj x) : Amb n) : Tensor n l))
          (fun q : Config (Site a' a') n =>
            (harmonic l (q ((Periods.square a' a').proj x) : Amb n) : Tensor n l)) := by
      intro a a' _ _ h; subst h; rfl
    exact key _ _ (h 0 le_rfl)
  | succ m ih =>
    have key : ∀ (a a' c c' : ℕ) [NeZero a] [NeZero a'] [NeZero c] [NeZero c'] (_ : a = a')
        (_ : c = c') (d₀ : Config (Site a a) n → ℝ) (d₀' : Config (Site a' a') n → ℝ)
        (_ : HEq d₀ d₀') (d₁ : Config (Site c c) n → ℝ) (d₁' : Config (Site c' c') n → ℝ)
        (_ : HEq d₁ d₁') (S : Config (Site a a) n → Tensor n l)
        (S' : Config (Site a' a') n → Tensor n l) (_ : HEq S S'),
        HEq (belowStep g b (0 + m) a c d₀ d₁ S) (belowStep g b (0 + m) a' c' d₀' d₁' S') := by
      intro a a' c c' _ _ _ _ h1 h2 d₀ d₀' h3 d₁ d₁' h4 S S' h5
      subst h1 h2; cases h3; cases h4; cases h5; rfl
    exact key _ _ _ _ (h (0 + m) (by omega)) (h (0 + m + 1) (by omega)) _ _
      (density_heq g b β T T' (0 + m) fun k hk => h k (by omega)) _ _
      (density_heq g b β T T' (0 + m + 1) fun k hk => h k (by omega)) _ _
      (ih fun k hk => h k (by omega))

private theorem moments_congr (G : ℕ → Lattice → Lattice → ℝ) (B : ℕ → ℝ) (j : ℕ) (p : NNReal)
    (M A : ℝ) (D : SpinPredictionData n l g b 0) (h : ∀ k ≤ j, T k = T' k) :
    SpinPredictionMoments G B j β p M A (rectChain T T) D ↔
      SpinPredictionMoments G B j β p M A (rectChain T' T') D := by
  rw [moments_iff_body, moments_iff_body]
  refine forall_congr' fun m => forall_congr' fun hm => forall_congr' fun x => ?_
  exact body_congr g b G B j p M A D m x (h _ (by omega))
    (density_heq g b β T T' (0 + m) fun k hk => h k (by omega))
    (iter_heq g b β T T' x m fun k hk => h k (by omega))
    (fun hmj => ⟨h _ (by omega),
      density_heq g b β T T' (0 + m + 1) fun k hk => h k (by omega)⟩)

theorem moments_prefix : PointPredictionPrefix.Stmt := by
  intro n l L t j J _ _ hj g b B G β M C p D
  refine moments_congr g b β _ _ G B j p M C D fun k hk => ?_
  unfold towerSide
  rw [← mul_assoc, ← pow_add]
  congr 2
  omega

end SigmaModel.PointPatchPrefix
namespace SigmaModel

theorem PointPredictionPrefix.proof : PointPredictionPrefix.Stmt :=
  PointPatchPrefix.moments_prefix

end SigmaModel

