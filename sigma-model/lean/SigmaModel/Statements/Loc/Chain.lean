module

public import SigmaModel.Statements.Loc.Derivatives
public import Mathlib.Tactic.Linarith

/-! l.loc.rectangle/ii (L2771, L2781–L2783), e.loc.tail (L2808–L2812),
p.loc.derivatives/i and p.loc.derivatives/ii (L2858–L2870, L2873–L3021).
Transport of the level estimates to compatible rectangular histories. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel

/-- Converse of `rectChain_isCompatible`: admission of a rectangular chain fixes its sides. -/
theorem rectChain_sides (φ : ℝ → ℝ) (L : ℕ) (t w : ℕ → ℕ) [∀ i, NeZero (t i)]
    [∀ i, NeZero (w i)] (j : ℕ)
    (h : (rectChain t w).IsCompatible (fun _ => ordinaryGrid φ L) j) :
    ∀ i < j, t i = L * t (i + 1) ∧ w i = L * w (i + 1) := by
  intro i hi
  have h0 : ∀ Y : Lattice, (ordinaryGrid φ L).mat *ᵥ Y = fun μ => (L : ℤ) * Y μ := by
    intro Y; funext μ
    fin_cases μ <;>
      simp [StepGrid.mat, ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp : ∀ (a b : ℕ) (z : Lattice), (Periods.square a b).proj z = 0 ↔
      (a : ℤ) ∣ z 0 ∧ (b : ℤ) ∣ z 1 := by
    intro a b z
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Prod.ext_iff
  have hc : ∀ x : Lattice, (Periods.square (t i) (w i)).proj x = 0 ↔
      ∃ Y, (Periods.square (t (i + 1)) (w (i + 1))).proj Y = 0 ∧
        x = (ordinaryGrid φ L).mat *ᵥ Y := h i hi
  constructor
  · apply Nat.dvd_antisymm
    · have := (hc (fun μ => (L : ℤ) * (![(t (i + 1) : ℤ), 0] : Lattice) μ)).mpr
        ⟨![(t (i + 1) : ℤ), 0], (hp _ _ _).mpr (by simp), (h0 _).symm⟩
      have := ((hp _ _ _).mp this).1
      simp only [Matrix.cons_val_zero] at this
      exact_mod_cast this
    · obtain ⟨Y, hY, he⟩ := (hc ![(t i : ℤ), 0]).mp ((hp _ _ _).mpr (by simp))
      obtain ⟨m, hm⟩ := ((hp _ _ _).mp hY).1
      have := congrFun he 0
      rw [h0] at this
      simp only [Matrix.cons_val_zero, hm] at this
      have h1 : ((L * t (i + 1) : ℕ) : ℤ) ∣ (t i : ℤ) := ⟨m, by push_cast; linarith⟩
      exact_mod_cast h1
  · apply Nat.dvd_antisymm
    · have := (hc (fun μ => (L : ℤ) * (![0, (w (i + 1) : ℤ)] : Lattice) μ)).mpr
        ⟨![0, (w (i + 1) : ℤ)], (hp _ _ _).mpr (by simp), (h0 _).symm⟩
      have := ((hp _ _ _).mp this).2
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      exact_mod_cast this
    · obtain ⟨Y, hY, he⟩ := (hc ![0, (w i : ℤ)]).mp ((hp _ _ _).mpr (by simp))
      obtain ⟨m, hm⟩ := ((hp _ _ _).mp hY).2
      have := congrFun he 1
      rw [h0] at this
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hm] at this
      have h1 : ((L * w (i + 1) : ℕ) : ℤ) ∣ (w i : ℤ) := ⟨m, by push_cast; linarith⟩
      exact_mod_cast h1

private theorem observe_heq {n : ℕ} (g : StepGrid) (β : ℝ) {a a' c c' d d' e e' : ℕ}
    [NeZero a] [NeZero a'] [NeZero c] [NeZero c'] [NeZero d] [NeZero d'] [NeZero e] [NeZero e']
    (ha : a = a') (hc : c = c') (hd : d = d') (he : e = e')
    (f : Config (Site a c) n → ℝ) (f' : Config (Site a' c') n → ℝ) (hf : HEq f f') :
    HEq (g.observe (Periods.square a c) (Periods.square d e) β f)
      (g.observe (Periods.square a' c') (Periods.square d' e') β f') := by
  subst ha hc hd he
  cases hf
  rfl

private theorem gibbs_heq {n : ℕ} (β : ℝ) {a a' c c' : ℕ}
    [NeZero a] [NeZero a'] [NeZero c] [NeZero c'] (ha : a = a') (hc : c = c') :
    HEq (fun q : Config (Site a c) n => Real.exp (-periodEnergy (Periods.square a c).proj β q))
      (fun q : Config (Site a' c') n =>
        Real.exp (-periodEnergy (Periods.square a' c').proj β q)) := by
  subst ha hc
  rfl

theorem rectChain_observed_heq {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (t w t' w' : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
    [∀ j, NeZero (t' j)] [∀ j, NeZero (w' j)] :
    ∀ i, (∀ k ≤ i, t k = t' k ∧ w k = w' k) →
      HEq ((rectChain t w).observed (n := n) g b ((rectChain t w).gibbs β) i)
        ((rectChain t' w').observed (n := n) g b ((rectChain t' w').gibbs β) i)
  | 0, h => gibbs_heq β (h 0 le_rfl).1 (h 0 le_rfl).2
  | i + 1, h => observe_heq (g i) (b i) (h i (by omega)).1 (h i (by omega)).2
      (h (i + 1) le_rfl).1 (h (i + 1) le_rfl).2 _ _
      (rectChain_observed_heq g b β t w t' w' i fun k hk => h k (by omega))

private theorem partition_eq {n : ℕ} (β : ℝ) {a a' c c' : ℕ}
    [NeZero a] [NeZero a'] [NeZero c] [NeZero c'] (ha : a = a') (hc : c = c') :
    periodPartition (Periods.square a c).proj n β =
      periodPartition (Periods.square a' c').proj n β := by
  subst ha hc
  rfl

/-- Any property of one level and its unnormalized density passes between two rectangular
chains with the same sides through that level. -/
theorem rectChain_level_congr {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (t w t' w' : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
    [∀ j, NeZero (t' j)] [∀ j, NeZero (w' j)] (h : ∀ k ≤ i, t k = t' k ∧ w k = w' k)
    (P : ∀ (a c : ℕ) [NeZero a] [NeZero c], ℝ → (Config (Site a c) n → ℝ) → Prop)
    (hP : P (t i) (w i) (periodPartition ((rectChain t w).per 0).proj n β)
      ((rectChain t w).observed g b ((rectChain t w).gibbs β) i)) :
    P (t' i) (w' i) (periodPartition ((rectChain t' w').per 0).proj n β)
      ((rectChain t' w').observed g b ((rectChain t' w').gibbs β) i) := by
  have key : ∀ {a a' c c' : ℕ} [NeZero a] [NeZero a'] [NeZero c] [NeZero c']
      (_ : a = a') (_ : c = c') {Z Z' : ℝ} (_ : Z = Z')
      (f : Config (Site a c) n → ℝ) (f' : Config (Site a' c') n → ℝ) (_ : HEq f f'),
      P a c Z f → P a' c' Z' f' := by
    intro a a' c c' _ _ _ _ ha hc Z Z' hZ f f' hf hp
    subst ha hc hZ
    cases hf
    exact hp
  exact key (h i le_rfl).1 (h i le_rfl).2
    (partition_eq β (h 0 (Nat.zero_le _)).1 (h 0 (Nat.zero_le _)).2) _ _
    (rectChain_observed_heq g b β t w t' w' i h) hP

/-- The sides of a compatible chain through level `i` are the tower over the sides at `i`. -/
theorem towerSide_of_chain (L : ℕ) (t : ℕ → ℕ) (i : ℕ) (h : ∀ k < i, t k = L * t (k + 1)) :
    ∀ k ≤ i, towerSide L (t i) i k = t k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simp [towerSide]
  | succ m ih =>
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h (k + m) (by omega)
    unfold towerSide at h1 ⊢
    rw [show k + (m + 1) - k = m + 1 by omega, pow_succ, mul_assoc]
    rw [show k + (m + 1) = k + m + 1 by omega, ← h2]
    rwa [show k + m - k = m by omega] at h1

/-- Availability also depends on the sides through the last level only. -/
theorem rectChain_isAvailable_congr {n : ℕ} (K : StepRules) (s : StepScales n) (β : ℝ)
    (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (i : ℕ)
    (t w t' w' : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
    [∀ j, NeZero (t' j)] [∀ j, NeZero (w' j)] (h : ∀ k ≤ i, t k = t' k ∧ w k = w' k)
    (hK : K.IsAvailable s β b Y i (rectChain t w)) :
    K.IsAvailable s β b Y i (rectChain t' w') := by
  intro k hk
  exact rectChain_level_congr K.grid b β k t w t' w' (fun l hl => h l (hl.trans hk))
    (fun a c _ _ _ f => ∀ v : ℝ, (Periods.square a c).Long v →
      K.DensityAt s k (b k) (Y k) (Periods.square a c) v f) (hK k hk)


/-- `LocDerivativeNear.AtExponent` on a rectangular history compatible through level `i`.
Availability is at `i`, obtained by restricting a prefix at history length `J ≥ i`. -/
def LocDerivativeNear.OnChain (D : ℕ) : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (K : StepRules) (φ : ℝ → ℝ) (A : ℕ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
    LocRegularRules K φ L A C_L σ →
    ∀ P Dlog : ℝ, 1000 ≤ P → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ Ksites : ℝ, 0 < Ksites → ∃ Csites b₀ : ℝ, 0 < Csites ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (i : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
    b 0 = β → (∀ k < i, 1 ≤ b k) →
    (∀ k < i, t k = L * t (k + 1) ∧ w k = L * w (k + 1)) →
    LocScaleRange n L P Dlog s i (b i) → (∀ k ≤ i, s.InRange k (b k)) → b₀ ≤ b i →
    IsRemaining n β ((L : ℝ) ^ i) (B i) → s.InRange i (B i) →
    LocDerivativeSides D (t i) (w i) (b i) →
    let X := rectChain t w
    let T := X.per i
    let μ := X.locMarginal (n := n) K.grid b β i
    let U := X.locAction (n := n) K.grid b β i
    let s₀ := Real.log (b i)
    let sig := 1 + Real.log (B i)
    (i = 0 ∨ K.IsAvailable s β b Y i X) →
    ∀ S : Finset (X.Grp i), (S.card : ℝ) ≤ b i ^ Ksites →
    ∃ F : TermFamily ℝ n (X.Grp i),
      (0 < i → ∃ V : WeightFamily ℝ n (X.Grp i),
        F.IsRegular T 8 (s.M i) (s.u i) 64 (s.δ i) ∧
        V.IsRegular T (s.M i) (s.u i) 64 (s.ω i) ∧
        (Y i).Agrees T (min (t i) (w i) : ℝ) F V ∧
        ∀ q, X.observed K.grid b (X.gibbs β) i q =
          T.densityForm K.geom i K.sym (b i) (s.u i) (K.poly i) (Y i).vol F V q) ∧
      ∃ good : Set (Config (X.Grp i) n), MeasurableSet good ∧
        μ goodᶜ ≤ ENNReal.ofReal (Csites * Real.exp (-c * sig ^ 12)) ∧
        ∀ q ∈ good,
          (∀ e : EdgeOf (X.Grp i), (∃ x ∈ S,
            (min (T.graphDist x e.1) (T.graphDist x (T.tip e)) : ℝ) ≤ s₀ ^ 20) →
              ‖T.diff q e‖ ≤ (Real.sqrt (b i))⁻¹ * s₀ ^ 8) ∧
          ∀ (word : LocWord (X.Grp i) n), 1 ≤ word.length → word.length ≤ 7 →
            word.IsUnit → (∀ a ∈ word, a.1 ∈ S) → ∀ restore : Bool,
            let exponent := if i = 0 then fun q' => -periodEnergy T.proj β q'
              else locExponent T K i (b i) (s.u i) F restore (s₀ ^ 14) q
            |locWordDeriv word (fun q' => U q' + exponent q') q| ≤
              C * Real.exp (-c * sig ^ 9)

theorem LocDerivativeNear.onChain {D : ℕ} (h : LocDerivativeNear.AtExponent D) :
    LocDerivativeNear.OnChain D := by
  intro n L _ hn hL K φ A C_L σ hK P Dlog hP
  obtain ⟨c, C, hc, hC, h⟩ := h n L hn hL K φ A C_L σ hK P Dlog hP
  refine ⟨c, C, hc, hC, fun Ksites hKs => ?_⟩
  obtain ⟨Csites, b₀, hCs, hb₀, h⟩ := h Ksites hKs
  refine ⟨Csites, b₀, hCs, hb₀, ?_⟩
  intro s β b B Y i t w _ _ hb0 hb1 hside hrange hin hbi hrem hB hD X T μ U s₀ sig hav
  have hs : ∀ k ≤ i, t k = towerSide L (t i) i k ∧ w k = towerSide L (w i) i k := fun k hk =>
    ⟨(towerSide_of_chain L t i (fun j hj => (hside j hj).1) k hk).symm,
      (towerSide_of_chain L w i (fun j hj => (hside j hj).2) k hk).symm⟩
  have hav' : i = 0 ∨ K.IsAvailable s β b Y i
      (rectChain (towerSide L (t i) i) (towerSide L (w i) i)) :=
    hav.imp_right (rectChain_isAvailable_congr K s β b Y i t w _ _ hs)
  have h' := h s β b B Y i (t i) (w i) hb0 hb1 hrange hin hbi hrem hB hD hav'
  exact rectChain_level_congr K.grid b β i _ _ t w
    (fun k hk => ⟨(hs k hk).1.symm, (hs k hk).2.symm⟩)
    (fun a c' _ _ Z f =>
      let T := Periods.square a c'
      let μ := (productUnif (Site a c') n).withDensity fun q => ENNReal.ofReal (f q / Z)
      let U := fun q => -Real.log (f q / Z)
      ∀ S : Finset (Site a c'), (S.card : ℝ) ≤ b i ^ Ksites →
      ∃ F : TermFamily ℝ n (Site a c'),
      (0 < i → ∃ V : WeightFamily ℝ n (Site a c'),
        F.IsRegular T 8 (s.M i) (s.u i) 64 (s.δ i) ∧
        V.IsRegular T (s.M i) (s.u i) 64 (s.ω i) ∧
        (Y i).Agrees T (min (t i) (w i) : ℝ) F V ∧
        ∀ q, f q =
          T.densityForm K.geom i K.sym (b i) (s.u i) (K.poly i) (Y i).vol F V q) ∧
      ∃ good : Set (Config (Site a c') n), MeasurableSet good ∧
        μ goodᶜ ≤ ENNReal.ofReal (Csites * Real.exp (-c * sig ^ 12)) ∧
        ∀ q ∈ good,
          (∀ e : EdgeOf (Site a c'), (∃ x ∈ S,
            (min (T.graphDist x e.1) (T.graphDist x (T.tip e)) : ℝ) ≤ s₀ ^ 20) →
              ‖T.diff q e‖ ≤ (Real.sqrt (b i))⁻¹ * s₀ ^ 8) ∧
          ∀ (word : LocWord (Site a c') n), 1 ≤ word.length → word.length ≤ 7 →
            word.IsUnit → (∀ a ∈ word, a.1 ∈ S) → ∀ restore : Bool,
            let exponent := if i = 0 then fun q' => -periodEnergy T.proj β q'
              else locExponent T K i (b i) (s.u i) F restore (s₀ ^ 14) q
            |locWordDeriv word (fun q' => U q' + exponent q') q| ≤
              C * Real.exp (-c * sig ^ 9)) h'

/-- `LocDerivativeFar.AtExponent` on a rectangular history compatible through level `i`.
The current marginal and its derivatives transport by equality of observed densities. -/
def LocDerivativeFar.OnChain (D : ℕ) : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (K : StepRules) (φ : ℝ → ℝ) (A : ℕ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
    LocRegularRules K φ L A C_L σ →
    ∀ P Dlog : ℝ, 1000 ≤ P → ∀ (r : ℕ) (p : ℝ), 2 ≤ r → 1 ≤ p →
    ∃ c C b₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (i : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
    b 0 = β → (∀ k < i, 1 ≤ b k) →
    (∀ k < i, t k = L * t (k + 1) ∧ w k = L * w (k + 1)) →
    LocScaleRange n L P Dlog s i (b i) → (∀ k ≤ i, s.InRange k (b k)) → b₀ ≤ b i →
    LocDerivativeSides D (t i) (w i) (b i) →
    let X := rectChain t w
    (i = 0 ∨ K.IsAvailable s β b Y i X) →
    let T := X.per i
    let μ := X.locMarginal (n := n) K.grid b β i
    let U := X.locAction (n := n) K.grid b β i
    ∀ (word : LocWord (X.Grp i) n) (l : ℕ), word.length = r → word.IsUnit →
    (∃ a ∈ word, ∃ a' ∈ word, l ≤ T.graphDist a.1 a'.1) →
    b i ^ (D + 1) ≤ (l : ℝ) →
    eLpNorm (locWordDeriv word U) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * Real.exp (-c * l / b i ^ D))

theorem LocDerivativeFar.onChain {D : ℕ} (h : LocDerivativeFar.AtExponent D) :
    LocDerivativeFar.OnChain D := by
  intro n L _ hn hL K φ A C_L σ hK P Dlog hP r p hr hp
  obtain ⟨c, C, b₀, hc, hC, hb₀, h⟩ := h n L hn hL K φ A C_L σ hK P Dlog hP r p hr hp
  refine ⟨c, C, b₀, hc, hC, hb₀, ?_⟩
  intro s β b Y i t w _ _ hb0 hb1 hside hrange hin hbi hD X hav
  have hs : ∀ k ≤ i, t k = towerSide L (t i) i k ∧ w k = towerSide L (w i) i k := fun k hk =>
    ⟨(towerSide_of_chain L t i (fun j hj => (hside j hj).1) k hk).symm,
      (towerSide_of_chain L w i (fun j hj => (hside j hj).2) k hk).symm⟩
  have hav' : i = 0 ∨ K.IsAvailable s β b Y i
      (rectChain (towerSide L (t i) i) (towerSide L (w i) i)) :=
    hav.imp_right (rectChain_isAvailable_congr K s β b Y i t w _ _ hs)
  have h' := h s β b Y i (t i) (w i) hb0 hb1 hrange hin hbi hD hav'
  exact rectChain_level_congr K.grid b β i _ _ t w
    (fun k hk => ⟨(hs k hk).1.symm, (hs k hk).2.symm⟩)
    (fun a c' _ _ Z f =>
      let T := Periods.square a c'
      let μ := (productUnif (Site a c') n).withDensity fun q => ENNReal.ofReal (f q / Z)
      let U := fun q => -Real.log (f q / Z)
      ∀ (word : LocWord (Site a c') n) (l : ℕ), word.length = r → word.IsUnit →
      (∃ a ∈ word, ∃ a' ∈ word, l ≤ T.graphDist a.1 a'.1) →
      b i ^ (D + 1) ≤ (l : ℝ) →
      eLpNorm (locWordDeriv word U) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C * Real.exp (-c * l / b i ^ D))) h'

/-- `LocBondTail.Stmt` on a rectangular history compatible through level `i`.
The measurable chord events are taken in the transported current marginal. -/
def LocBondTail.OnChain : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
    (ordinaryGrid φ L).IsRegular A → K.grid = (fun _ => ordinaryGrid φ L) →
    K.geom.IsValid φ L C_L → K.geom.c₀ ≤ 1 → (∀ i, CoefBound (K.poly i) σ C_L) →
    ∀ P D : ℝ, 1000 ≤ P → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
    ∃ cε b₀ : ℝ, 0 < cε ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (i : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
    b 0 = β → (∀ k < i, 0 < b k) →
    (∀ k < i, t k = L * t (k + 1) ∧ w k = L * w (k + 1)) →
    LocScaleRange n L P D s i (b i) → b₀ ≤ b i → 4 ∣ t i → 4 ∣ w i →
    let X := rectChain t w
    (i = 0 ∨ K.IsAvailable s β b Y i X) →
    let T := X.per i
    let μ := X.locMarginal (n := n) K.grid b β i
    let logb := Real.log (b i)
    ∀ I : Finset (EdgeOf (X.Grp i)),
      μ {q | ∀ e ∈ I, (Real.sqrt (b i))⁻¹ * logb ^ 8 < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-c * I.card * logb ^ 16)) ∧
      μ {q | ∀ e ∈ I, ε * s.u i < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-cε * I.card * logb ^ (2 * P)))

theorem LocBondTail.onChain (h : LocBondTail.Stmt) : LocBondTail.OnChain := by
  intro n L _ hn hL φ A K C_L σ hA hg hK hc₀ hσ P Dlog hP
  obtain ⟨c, hc, h⟩ := h n L hn hL φ A K C_L σ hA hg hK hc₀ hσ P Dlog hP
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨cε, b₀, hcε, hb₀, h⟩ := h ε hε
  refine ⟨cε, b₀, hcε, hb₀, ?_⟩
  intro s β b Y i t w _ _ hb0 hb1 hside hrange hbi ht hw X hav
  have hs : ∀ k ≤ i, t k = towerSide L (t i) i k ∧ w k = towerSide L (w i) i k := fun k hk =>
    ⟨(towerSide_of_chain L t i (fun j hj => (hside j hj).1) k hk).symm,
      (towerSide_of_chain L w i (fun j hj => (hside j hj).2) k hk).symm⟩
  have hav' : i = 0 ∨ K.IsAvailable s β b Y i
      (rectChain (towerSide L (t i) i) (towerSide L (w i) i)) :=
    hav.imp_right (rectChain_isAvailable_congr K s β b Y i t w _ _ hs)
  have h' := h s β b Y i (t i) (w i) hb0 hb1 hrange hbi ht hw hav'
  exact rectChain_level_congr K.grid b β i _ _ t w
    (fun k hk => ⟨(hs k hk).1.symm, (hs k hk).2.symm⟩)
    (fun a c' _ _ Z f =>
      let T := Periods.square a c'
      let μ := (productUnif (Site a c') n).withDensity fun q => ENNReal.ofReal (f q / Z)
      let logb := Real.log (b i)
      ∀ I : Finset (EdgeOf (Site a c')),
        μ {q | ∀ e ∈ I, (Real.sqrt (b i))⁻¹ * logb ^ 8 < ‖T.diff q e‖} ≤
          ENNReal.ofReal (Real.exp (-c * I.card * logb ^ 16)) ∧
        μ {q | ∀ e ∈ I, ε * s.u i < ‖T.diff q e‖} ≤
          ENNReal.ofReal (Real.exp (-cε * I.card * logb ^ (2 * P)))) h'

end SigmaModel
