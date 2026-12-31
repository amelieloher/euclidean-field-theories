module

public import SigmaModel.Proofs.Cost.AngleTensor.History
public import SigmaModel.Statements.Spin.Errors

/-! Prefix transfer of the local divergence and error fields at L7636–L7643.
The density congruence follows
Point/Patch/Prefix.lean. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.PointDyadic

variable {n l : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (T T' : ℕ → ℕ) [∀ i, NeZero (T i)] [∀ i, NeZero (T' i)]

private theorem observe_heq (G : StepGrid) (c : ℝ) {a a' d d' : ℕ}
    [NeZero a] [NeZero a'] [NeZero d] [NeZero d']
    (ha : a = a') (hd : d = d') {f : Config (Site a a) n → ℝ}
    {f' : Config (Site a' a') n → ℝ} (hf : HEq f f') :
    HEq (G.observe (Periods.square a a) (Periods.square d d) c f)
      (G.observe (Periods.square a' a') (Periods.square d' d') c f') := by
  subst ha hd
  cases hf
  rfl

private theorem gibbs_heq (h : T 0 = T' 0) :
    HEq ((rectChain T T).gibbs (n := n) β) ((rectChain T' T').gibbs (n := n) β) := by
  have key : ∀ (a a' : ℕ) [NeZero a] [NeZero a'], a = a' →
      HEq (fun q : Config (Site a a) n => Real.exp (-periodEnergy (Periods.square a a).proj β q))
        (fun q : Config (Site a' a') n =>
          Real.exp (-periodEnergy (Periods.square a' a').proj β q)) := by
    intro a a' _ _ h
    subst h
    rfl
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
    intro a a' _ _ h
    subst h
    rfl
  exact key _ _ h

private theorem density_heq (i : ℕ) (h : ∀ k ≤ i, T k = T' k) :
    HEq ((rectChain T T).locDensity (n := n) g b β i)
      ((rectChain T' T').locDensity (n := n) g b β i) := by
  have key : ∀ (a a' : ℕ) (_ : a = a') (f : Config (Site a a) n → ℝ)
      (f' : Config (Site a' a') n → ℝ) (_ : HEq f f') (z z' : ℝ) (_ : z = z'),
      HEq (fun q => f q / z) (fun q => f' q / z') := by
    rintro a _ rfl f _ ⟨⟩ z _ rfl
    rfl
  exact key _ _ (h i le_rfl) _ _ (observed_heq g b β T T' i h) _ _
    (part_eq β T T' (h 0 (Nat.zero_le _)))

private noncomputable def below (i a c : ℕ) [NeZero a] [NeZero c]
    (d₀ : Config (Site a a) n → ℝ) (d₁ : Config (Site c c) n → ℝ)
    (V : Config (Site c c) n) : Measure (Config (Site a a) n) :=
  (productUnif (Site a a) n).withDensity fun q => ENNReal.ofReal
    (d₀ q * (∏ Y, (g i).blockKernel (b i)
      (fun k => (q ((Periods.square a a).siteOf (g i) (Periods.square c c) Y k) : Amb n))
      (V Y)) / d₁ V)

private theorem below_heq (i : ℕ) (h : ∀ k ≤ i+1, T k = T' k) :
    HEq ((rectChain T T).locBelow (n := n) g b β i)
      ((rectChain T' T').locBelow (n := n) g b β i) := by
  have key : ∀ (a a' c c' : ℕ) [NeZero a] [NeZero a'] [NeZero c] [NeZero c'],
      a = a' → c = c' →
      ∀ (d₀ : Config (Site a a) n → ℝ) (d₀' : Config (Site a' a') n → ℝ)
        (d₁ : Config (Site c c) n → ℝ) (d₁' : Config (Site c' c') n → ℝ),
        HEq d₀ d₀' → HEq d₁ d₁' →
        HEq (below g b i a c d₀ d₁) (below g b i a' c' d₀' d₁') := by
    intro a a' c c' _ _ _ _ ha hc d₀ d₀' d₁ d₁' h₀ h₁
    subst ha hc
    cases h₀
    cases h₁
    rfl
  exact key _ _ _ _ (h i (by omega)) (h (i+1) le_rfl) _ _ _ _
    (density_heq g b β T T' i fun k hk => h k (by omega))
    (density_heq g b β T T' (i+1) h)

private theorem joint_heq (i : ℕ) (h : ∀ k ≤ i+1, T k = T' k) :
    HEq ((rectChain T T).spinJoint (n := n) g b β i)
      ((rectChain T' T').spinJoint (n := n) g b β i) := by
  let P (a c : Fin (i+2) → ℕ) [∀ k, NeZero (a k)] [∀ k, NeZero (c k)]
      (μ : Measure (∀ k : Fin (i+2), Config (Site (a k) (c k)) n)) :=
    HEq ((rectChain T T).spinJoint (n := n) g b β i)
      (μ.map (fun q => (q ⟨i, by omega⟩, q ⟨i+1, by omega⟩)))
  exact CostAngleTensor.history_prefix_congr T T T' T' (fun k hk => ⟨h k hk,h k hk⟩)
    g b β P (by rfl)

/-- The part of a local defect used for returning a prediction to level zero. -/
@[expose] def DefectField (D : SpinPredictionData n l g b 0) (X : TorusChain)
    (i : ℕ) (x : Lattice) (p : ℝ≥0) (M C : ℝ) : Prop :=
  open Classical in
  ∃ (U : Config (X.Grp i) n × Config (X.Grp (i+1)) n → SpinTensorField (X.Grp i) n l)
    (err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → Tensor n l),
    StronglyMeasurable U ∧ SpinLpLe (X.spinJoint g b β i) p err (C * (b i)^(-M)) ∧
    (∀ V a, SpinWeakDivergence (X.locBelow g b β i V)
      (fun q y => U (q,V) y a)
      (fun q => (D.eval (X.per i) i x q -
        D.factor i x • D.eval (X.per (i+1)) (i+1) x V) a - err (q,V) a)) ∧
    ∀ y q V a,
      ((¬ ∃ z ∈ spinWindow (ancestor g 0 x i) (6 * spinRadius 1 (b i)),
        (X.per i).proj z = y) → U (q,V) y a = 0) ∧
      ‖U (q,V) y a‖ ≤ C * spinNoise (b i)^2 *
        spinDecay ((X.per i).dist y ((X.per i).proj (ancestor g 0 x i)))

theorem DefectField.of_local {D : SpinPredictionData n l g b 0}
    {X : TorusChain} {i : ℕ} {x : Lattice} {p : ℝ≥0} {M C : ℝ}
    (h : SpinLocalErrors D β X i x p M C) : DefectField g b β D X i x p M C := by
  classical
  unfold SpinLocalErrors SpinPredictionData.defect at h
  dsimp only at h
  generalize hi : 0 + i = v at h
  have hv : v = i := by omega
  clear hi
  subst v
  obtain ⟨U, e, hU, he, hw, hfield⟩ := h
  refine ⟨U, e, hU, he, hw, fun y q V a => ⟨?_, (hfield y).1 q V a |>.2⟩⟩
  intro hy
  exact (hfield y).1 q V a |>.1 (fun hm => hy (Finset.mem_image.mp hm))

private def Body (D : SpinPredictionData n l g b 0)
    (i : ℕ) (x : Lattice) (p : ℝ≥0) (M C : ℝ)
    (a c : ℕ) [NeZero a] [NeZero c]
    (μ : Measure (Config (Site a a) n × Config (Site c c) n))
    (π : Config (Site c c) n → Measure (Config (Site a a) n)) : Prop :=
  open Classical in
  let A := Periods.square a a
  let A' := Periods.square c c
  ∃ (U : Config (Site a a) n × Config (Site c c) n → SpinTensorField (Site a a) n l)
    (err : Config (Site a a) n × Config (Site c c) n → Tensor n l),
    StronglyMeasurable U ∧ SpinLpLe μ p err (C * (b i)^(-M)) ∧
    (∀ V k, SpinWeakDivergence (π V) (fun q y => U (q,V) y k)
      (fun q => (D.eval A i x q - D.factor i x • D.eval A' (i+1) x V) k - err (q,V) k)) ∧
    ∀ y q V k,
      ((¬ ∃ z ∈ spinWindow (ancestor g 0 x i) (6 * spinRadius 1 (b i)),
        A.proj z = y) → U (q,V) y k = 0) ∧
      ‖U (q,V) y k‖ ≤ C * spinNoise (b i)^2 *
        spinDecay (A.dist y (A.proj (ancestor g 0 x i)))

/-- The adjacent-level defect uses only the common prefix of the spatial sides. -/
theorem defect_prefix (D : SpinPredictionData n l g b 0)
    (i : ℕ) (x : Lattice) (p : ℝ≥0) (M C : ℝ) (h : ∀ k ≤ i+1, T k = T' k) :
    DefectField g b β D (rectChain T T) i x p M C ↔
      DefectField g b β D (rectChain T' T') i x p M C := by
  have key : ∀ (a a' c c' : ℕ) [NeZero a] [NeZero a'] [NeZero c] [NeZero c'],
      a = a' → c = c' →
      ∀ (μ : Measure (Config (Site a a) n × Config (Site c c) n))
        (μ' : Measure (Config (Site a' a') n × Config (Site c' c') n))
        (π : Config (Site c c) n → Measure (Config (Site a a) n))
        (π' : Config (Site c' c') n → Measure (Config (Site a' a') n)),
        HEq μ μ' → HEq π π' →
        (Body g b D i x p M C a c μ π ↔ Body g b D i x p M C a' c' μ' π') := by
    intro a a' c c' _ _ _ _ ha hc μ μ' π π' hμ hπ
    subst ha hc
    cases hμ
    cases hπ
    rfl
  unfold DefectField
  simpa only [Body, rectChain] using
    key _ _ _ _ (h i (by omega)) (h (i+1) le_rfl) _ _ _ _
      (joint_heq g b β T T' i h) (below_heq g b β T T' i h)

end SigmaModel.PointDyadic

