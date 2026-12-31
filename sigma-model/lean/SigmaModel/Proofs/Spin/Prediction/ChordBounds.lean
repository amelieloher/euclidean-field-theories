module

public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Loc.Chords.Closed.LocChords
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Cost.AngleChord.ChordMoment

/-!
# Spatial chord moments on the prediction prefix
L3535–L3539. Extend the admitted chain past the chord lag and transport
the one-level marginal back to the original rectangular period.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory
open scoped ENNReal NNReal

theorem free_tower_unique {g : ℕ → StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ κ' : ℕ → Lattice → ℝ} {C C' : ℕ → Lattice → Lattice → ℝ}
    (hg : ∀ i, (g i).IsRegular A) (hf : ∀ i, IsForm F (κ i))
    (h : IsFreeTower g κ C) (h' : IsFreeTower g κ' C') (hbase : κ 0 = κ' 0) :
    κ = κ' ∧ C = C' := by
  have one (i : ℕ) (he : κ i = κ' i) : C i = C' i := by
    obtain ⟨c, B, _, _, H⟩ := Covariance.proof A F (g i).side
    obtain ⟨_, D, hD, hu, _⟩ := H (g i) (hg i) rfl (κ i) (hf i)
    have hC' := h'.cov i
    rw [← he] at hC'
    exact (hu _ (h.cov i)).trans (hu _ hC').symm
  have hk (i : ℕ) : κ i = κ' i := by
    induction i with
    | zero => exact hbase
    | succ i ih => rw [h.next, h'.next, one i ih]
  exact ⟨funext hk, funext fun i => one i (hk i)⟩

private noncomputable def spatialNorm {n : ℕ} (a c : ℕ) [NeZero a] [NeZero c]
    (Z : ℝ) (f : Config (Site a c) n → ℝ) (x y : Lattice) (p : ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun q : Config (Site a c) n => (q ((Periods.square a c).proj x) : Amb n) -
    q ((Periods.square a c).proj y)) p
    ((productUnif (Site a c) n).withDensity fun q => ENNReal.ofReal (f q / Z))

theorem marginal_spatial_norm {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (t w t' w' : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    [∀ i, NeZero (t' i)] [∀ i, NeZero (w' i)]
    (i : ℕ) (hs : ∀ k ≤ i, t k = t' k ∧ w k = w' k)
    (x y : Lattice) (p : ℝ≥0∞) :
    let X := rectChain t w
    let X' := rectChain t' w'
    eLpNorm (fun q : Config (X.Grp i) n => (q ((X.per i).proj x) : Amb n) -
      q ((X.per i).proj y)) p (X.locMarginal g b β i) =
    eLpNorm (fun q : Config (X'.Grp i) n => (q ((X'.per i).proj x) : Amb n) -
      q ((X'.per i).proj y)) p (X'.locMarginal g b β i) := by
  let X := rectChain t w
  let A := eLpNorm (fun q : Config (X.Grp i) n => (q ((X.per i).proj x) : Amb n) -
      q ((X.per i).proj y)) p (X.locMarginal g b β i)
  exact rectChain_level_congr g b β i t w t' w' hs
    (fun a c _ _ Z f => A = spatialNorm a c Z f x y p) rfl

/-- The one-level chord moment on an extended admitted history. -/
theorem spatial_history_moment {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (i : Fin J) (e : EdgeOf (X.Grp i)) (p : ℕ) (hp : 0 < p) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (h : locMoment (X.locHistoryLaw (n := n) g b β J) p (fun _ => 1)
      (locChord g b i (.inl e)) ≤
      ENNReal.ofReal (C * Real.sqrt p) *
        locMoment (X.locHistoryLaw (n := n) g b β J) p (fun _ => 1) (fun _ => 1) +
      ENNReal.ofReal (C * Real.exp (-c * Real.log (b i)^8 / p)) *
        eLpNorm (fun _ : X.LocHistory J n => (1 : ℝ)) 2 (X.locHistoryLaw g b β J) ^ (p : ℝ)⁻¹) :
    eLpNorm (fun q : Config (X.Grp i) n => (q ((X.per i).tip e) : Amb n) - q e.1)
      (ENNReal.ofReal p) (X.locMarginal g b β i) ≤
      ENNReal.ofReal (C * (Real.sqrt p + 1) * spinNoise (b i)) := by
  let μ := X.locHistoryLaw (n := n) g b β J
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J X hcomp hr).1
  let f := fun q : Config (X.Grp i) n => (q ((X.per i).tip e) : Amb n) - q e.1
  let ff := fun q : X.LocHistory J n => f (q i.castSucc)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hff : Continuous ff := hf.comp (continuous_apply i.castSucc)
  have hnrm := CostAngleChord.unscale_chord μ (p := (p:ℝ)) (b := b i) (C := C) (c := c)
    (by exact_mod_cast hp) (hr i i.isLt).2 hC hc ff hff.stronglyMeasurable h
  rw [Tools.history_level_eLpNorm hn hcomp hr i.castSucc (ENNReal.ofReal p) f
    hf.stronglyMeasurable.aestronglyMeasurable] at hnrm
  simpa [spinNoise, div_eq_mul_inv, f] using hnrm

theorem spatial_chords (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (Ag : ℕ → ℝ) (F : FormClass) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ),
    LocRegularRules K φ L Ag A σpoly →
    ∀ (P Dlog M₀ H : ℝ), 1000 ≤ P → 0 < M₀ → 2 ≤ H →
    ∃ (Kc c Pmin : ℝ), 1 ≤ Kc ∧ 0 < c ∧ 0 < Pmin ∧
    ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (N : ℕ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
      let s := (⟨L,H,P,Dlog,N⟩ : StepScales n)
      SpinActionInput K s F κ σpoly A β b Y → LocChordScales s L P Dlog H M₀ β b B →
      (∀ k, IsForm F (κ k)) → IsFreeTower K.grid κ C →
      ∀ (i : ℕ) (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
        let X := rectChain t w
        X.IsAdmitted K.grid s A i → LocMargin L N i (t 0) (w 0) (B i) Pper →
        Bmin ≤ B i → ∀ x : Lattice, ∀ d : Fin 2,
        ∀ p : ℕ, Even p → 2 ≤ p → (p : ℝ) ≤ Real.log (b i) ^ (3/2 : ℝ) →
        eLpNorm (fun q : Config (X.Grp i) n => (q ((X.per i).proj (x + unitStep d)) : Amb n) -
          q ((X.per i).proj x)) (ENNReal.ofReal p) (X.locMarginal K.grid b β i) ≤
          ENNReal.ofReal (Kc * (Real.sqrt p + 1) * spinNoise (b i)) := by
  obtain ⟨D, _, hch⟩ := LocChords.proof.1
  obtain ⟨L₀, hch⟩ := hch n hn φ Ag F
  refine ⟨max 3 L₀, le_max_left _ _, ?_⟩
  intro L _ hL hdy K A σpoly hr P Dlog M₀ H hP hM₀ hH
  have hL₃ : 3 ≤ L := (le_max_left _ _).trans hL
  have hL₂ : 2 ≤ L := by omega
  let C₁ := 8 / Real.log 2 + 1
  have hC₁ : 8 / Real.log 2 < C₁ := by dsimp [C₁]; linarith
  have hC₁p : 0 < C₁ := by dsimp [C₁]; positivity
  -- The free tower, when present, is unique from the nearest-neighbour form.
  by_cases ht : ∃ κ C, κ 0 = laplaceForm ∧ (∀ i, IsForm F (κ i)) ∧ IsFreeTower K.grid κ C
  · obtain ⟨κ₀, C₀, hbase, hform₀, ht₀⟩ := ht
    obtain ⟨c, Kc, b₀, hc, hKc, hb₀, hch⟩ := hch L hL₂ ((le_max_right _ _).trans hL)
      hdy K A σpoly κ₀ C₀ hr hform₀ hbase ht₀ P Dlog M₀ hP hM₀.le C₁ hC₁
    refine ⟨Kc, c, D+6, hKc, hc, by positivity, ?_⟩
    intro Pper hPper
    have h4 : 4 ∣ L := by
      obtain ⟨v, rfl⟩ := hdy
      have hv : 2 ≤ v := by by_contra! h; interval_cases v <;> omega
      exact pow_dvd_pow 2 hv
    obtain ⟨T, hT, hext⟩ := SpinActionInput.extend LocPrefixExtension.proof hn L hL₃ h4 A P
      Dlog M₀ H hM₀.le hH (D+2 : ℕ) C₁ (by positivity) hC₁p Pper (by push_cast; linarith)
    let Bmin := max T (M₀ + max b₀ (Real.exp 2))
    refine ⟨Bmin, hT.trans_le (le_max_left _ _), ?_⟩
    intro β N b B Y κ C s hinput hs hform ht i t w _ _ X had hm hBi x d p hp h₂ hmax
    have hEq := free_tower_unique (A := Ag) (fun i => by rw [hr.2.1]; exact hr.1)
      hform₀ ht₀ ht (hbase.trans hinput.2.1.symm)
    obtain ⟨rfl,rfl⟩ := hEq
    obtain ⟨J,t',w',it,iw,hJN,hst,hsw,hlag,had',hav',hlong,h4'⟩ :=
      hext K F κ₀ σpoly β b B Y s hr.2.1 hinput hs i (t 0) (w 0)
        ((le_max_left _ _).trans hBi) hm
    let t₂ := towerSide L t' J
    let w₂ := towerSide L w' J
    let X₂ := rectChain t₂ w₂
    have hi : i < J := by omega
    have hreg (j : ℕ) (hj : j < J) : (K.grid j).IsRegular Ag ∧ 0 < b j := by
      exact ⟨by rw [hr.2.1]; exact hr.1, zero_lt_one.trans_le
        (Tools.one_le_strength (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L))
          hH (hs.2.2.2 j (by omega)).1)⟩
    let μ := X₂.locHistoryLaw (n := n) K.grid b β J
    let : IsProbabilityMeasure μ :=
      (LocHistoryMarginals.proof n hn K.grid Ag b β J X₂ had'.compatible hreg).1
    have hb' : b₀ ≤ b i := by
      have ht := (le_max_right T (M₀ + max b₀ (Real.exp 2))).trans hBi
      linarith [(abs_le.mp (hs.2.2.2 i (by omega)).2.2).1, le_max_left b₀ (Real.exp 2)]
    have hlog : 2 ≤ Real.log (b i) := by
      have ht := (le_max_right T (M₀ + max b₀ (Real.exp 2))).trans hBi
      have he : Real.exp 2 ≤ b i := by
        linarith [(abs_le.mp (hs.2.2.2 i (by omega)).2.2).1, le_max_right b₀ (Real.exp 2)]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
    have hl : 1 ≤ locLag C₁ (b i) := by
      unfold locLag
      exact Nat.one_le_ceil_iff.mpr (mul_pos hC₁p (Real.log_pos (by linarith)))
    let e : EdgeOf (X₂.Grp i) := ((X₂.per i).proj x,d)
    have hmoment := hch H hH s β b B Y J t₂ w₂ hs had' hav' ⟨i,hi⟩ hb' hl
      (by change i + locLag C₁ (b i) ≤ J; omega)
      (fun j hj₁ hj₂ => by
        change j ≤ i + locLag C₁ (b i) at hj₂
        have hj : j < J := by omega
        refine ⟨(h4' j hj).1, (h4' j hj).2, ?_, ?_⟩
        · simpa only [Real.rpow_natCast] using (hlong j hj.le).1
        · simpa only [Real.rpow_natCast] using (hlong j hj.le).2)
      (fun _ => 1) ⟨measurable_const, fun _ _ _ => rfl⟩ (memLp_const 1)
      (.of_forall fun _ => zero_le_one) p hp h₂ hmax (.inl e)
    have hnorm := spatial_history_moment hn had'.compatible hreg ⟨i,hi⟩ e p (by omega)
      Kc c (by linarith) hc.le hmoment
    have hside := rectChain_sides φ L t w i (by rw [← hr.2.1]; exact had.compatible)
    have hside' := rectChain_sides φ L t₂ w₂ J (by rw [← hr.2.1]; exact had'.compatible)
    have hsides (j : ℕ) (hj : j ≤ i) : t j = t₂ j ∧ w j = w₂ j := by
      have hall : ∀ j ≤ i, t 0 = L^j * t j ∧ w 0 = L^j * w j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          obtain ⟨h₁,h₂⟩ := ih (by omega)
          obtain ⟨h₃,h₄⟩ := hside j (by omega)
          rw [h₃, ← mul_assoc, ← pow_succ] at h₁
          rw [h₄, ← mul_assoc, ← pow_succ] at h₂
          exact ⟨h₁,h₂⟩
      have hall' : ∀ j ≤ J, t₂ 0 = L^j * t₂ j ∧ w₂ 0 = L^j * w₂ j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          obtain ⟨h₁,h₂⟩ := ih (by omega)
          obtain ⟨h₃,h₄⟩ := hside' j (by omega)
          rw [h₃, ← mul_assoc, ← pow_succ] at h₁
          rw [h₄, ← mul_assoc, ← pow_succ] at h₂
          exact ⟨h₁,h₂⟩
      have hh : t 0 = t₂ 0 ∧ w 0 = w₂ 0 := by
        simpa [t₂,w₂,towerSide] using And.intro hst hsw
      obtain ⟨h₁,h₂⟩ := hall j hj
      obtain ⟨h₃,h₄⟩ := hall' j (by omega)
      exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity : 0 < L^j) (h₁.symm.trans (hh.1.trans h₃)),
        Nat.eq_of_mul_eq_mul_left (by positivity : 0 < L^j) (h₂.symm.trans (hh.2.trans h₄))⟩
    rw [marginal_spatial_norm K.grid b β t w t₂ w₂ i hsides (x+unitStep d) x]
    simpa [e, Periods.tip, map_add, Periods.step] using hnorm
  · refine ⟨1,1,1,by norm_num,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro β N b B Y κ C s hi hs hf hfree
    exact (ht ⟨κ,C,hi.2.1,hf,hfree⟩).elim

end SigmaModel.SpinPredictionBounds
