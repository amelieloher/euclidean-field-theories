module

public import SigmaModel.Proofs.Spin.Grouped.HistoryBound
public import SigmaModel.Proofs.Cost.AngleChord.ParentBounds
public import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# Grouped prediction errors
SpinGroupedErrors, L3556–L3567 and L3593–L3602.
The scalar energy estimate, period convolution, and parent chord telescope
are applied with the constants chosen before the depth and period.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

open SpinGrouped

private theorem strength_comparison {n L N j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H P Dlog M₀ β : ℝ} {b B : ℕ → ℝ}
    (hs : LocChordScales (⟨L,H,P,Dlog,N⟩ : StepScales n) L P Dlog H M₀ β b B)
    (hj : j ≤ N) (hb : 2*M₀+4 ≤ B j) :
    ∀ i ≤ j, 0 < b i ∧ B j / 2 ≤ b i ∧ b j ≤ 2*B j := by
  intro i hi
  have h := hs.2.2.2 i (hi.trans hj)
  have hj' := hs.2.2.2 j hj
  have hanti := SpinPredictionBounds.remaining_anti hn hL h.2.1 hj'.2.1 hi
  have hM : 0 ≤ M₀ := (abs_nonneg _).trans h.2.2
  obtain ⟨hlo,hhi⟩ := abs_le.mp h.2.2
  obtain ⟨hlo',hhi'⟩ := abs_le.mp hj'.2.2
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem noise_estimates {b B b' : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hlo : B/2 ≤ b') (hhi : b ≤ 2*B) :
    spinNoise b' ≤ 2*spinNoise b ∧ 1/Real.sqrt B ≤ 2*spinNoise b := by
  have hb' : 0 < b' := by linarith
  have hroot : Real.sqrt b ≤ 2*Real.sqrt b' := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hb'.le]
    nlinarith
  have hroot' : Real.sqrt b ≤ 2*Real.sqrt B := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hB.le]
    nlinarith
  constructor
  · unfold spinNoise
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hb')
      (Real.sqrt_pos.mpr hb)]
    simpa only [one_mul] using hroot
  · unfold spinNoise
    rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.sqrt_pos.mpr hB) (Real.sqrt_pos.mpr hb)]
    simpa only [one_mul] using hroot'

theorem SpinGroupedErrors.proof : SpinGroupedErrors.Stmt := by
  classical
  intro n hn φ hφ F
  obtain ⟨Ag,Lg,hGrid⟩ := GridInstances.proof φ hφ
  obtain ⟨Lp,hLp,hpar⟩ := CostAngleChord.parent_bounds n hn φ Ag F
  refine ⟨max Lg Lp, hLp.trans (le_max_right _ _), ?_⟩
  intro L _ hL hdy K σ A P Dlog H M₀ A' hA l p M d hl hp hM
  have hL₃ : 3 ≤ L := hLp.trans ((le_max_right _ _).trans hL)
  have hL₂ : 2 ≤ L := by omega
  have hreg := (hGrid L ((le_max_left _ _).trans hL)).1
  let M₁ := max 1 M₀
  have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_left _ _)
  by_cases hsetup : LocRegularRules K φ L Ag A σ ∧ 1000 ≤ P ∧ 2 ≤ H ∧
      ∃ κ C, (∀ i, IsForm F (κ i)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ C
  · obtain ⟨hK,hP,hH,κ₀,C₀,hform,hbase,htower⟩ := hsetup
    by_cases hA' : 0 ≤ A'
    · let q : ℕ := 2 * ⌈(p : ℝ)⌉₊
      have hpq : (p : ℝ) ≤ q := by
        dsimp [q]
        push_cast
        linarith [Nat.le_ceil (p : ℝ), Nat.cast_nonneg (α := ℝ) ⌈(p : ℝ)⌉₊]
      have hq : 2 ≤ q := by
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
        exact_mod_cast hp'.trans hpq
      obtain ⟨Cp,Pmin,hCp,hPmin,hpar⟩ := hpar L ((le_max_right _ _).trans hL) hdy
        K A σ κ₀ C₀ hK hform hbase htower P Dlog M₁ H hP hM₁ hH q (even_two_mul _) hq
      let Jc := 2*(1+Cp)
      have hJc : 1 ≤ Jc := by dsimp [Jc]; linarith
      obtain ⟨Cg,hCg,hgroup⟩ := grouped_history n l hn hl p hp A' hA' Jc hJc
      refine ⟨Cg,Pmin,hCg,hPmin,?_⟩
      intro Pper hPper
      obtain ⟨Bmin,hBmin,hpar⟩ := hpar Pper hPper
      let b₀ := max Bmin (2*M₁+4)
      refine ⟨b₀,hBmin.trans_le (le_max_left _ _),?_⟩
      intro N β b B Y₀ κ C s hsetup k j hkj hj hBj t w _ _ X had hmargin D hTests m hm hLocal
      obtain ⟨hgrid,hinput,hform',htower',_,_,_,_,_,_,hsc⟩ := hsetup
      have hsc' : LocChordScales s L P Dlog H M₁ β b B := by
        exact ⟨hsc.1,hsc.2.1,hsc.2.2.1,fun i hi =>
          ⟨(hsc.2.2.2 i hi).1,(hsc.2.2.2 i hi).2.1,
            (hsc.2.2.2 i hi).2.2.trans (le_max_right _ _)⟩⟩
      have hN : N = gridTop n L H β := congrArg StepScales.N hsc.1
      have heq := SpinPredictionBounds.free_tower_unique
        (fun i => by rw [hK.2.1]; exact hreg)
        hform htower htower' (hbase.trans hinput.2.1.symm)
      obtain ⟨rfl,rfl⟩ := heq
      have hBs : 2*M₁+4 ≤ B j := (le_max_right ..).trans hBj
      have hstr := strength_comparison hn hL₂ hsc' hj hBs
      have hBpos : 0 < B j := by linarith
      have hnoise := noise_estimates hBpos (hstr j le_rfl).1
        (hstr (k+m) (by omega)).2.1 (hstr j le_rfl).2.2
      have hgj : 0 ≤ spinNoise (b j) := by unfold spinNoise; positivity
      have hsteps (i : ℕ) (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i :=
        ⟨by rw [hK.2.1]; exact hreg,(hstr i hi.le).1⟩
      let : IsProbabilityMeasure (X.locHistoryLaw (n := n) K.grid b β j) :=
        (LocHistoryMarginals.proof n hn K.grid Ag b β j X had.compatible hsteps).1
      have hside : 3 ≤ towerSide L t j 0 ∧ 3 ≤ towerSide L w j 0 := by
        obtain ⟨u, hju, _, ht, hw, _⟩ := hmargin
        have hu : 0 < u := by omega
        have hpow : 3 ≤ L^u := hL₃.trans (Nat.le_self_pow hu.ne' L)
        exact ⟨hpow.trans (Nat.le_of_dvd (NeZero.pos _) ht),
          hpow.trans (Nat.le_of_dvd (NeZero.pos _) hw)⟩
      have hch (i : Fin j) (x : X.Grp i) :
          eLpNorm (CostFixedPrediction.chordVector K.grid i (.inr x)) (p : ℝ≥0∞)
            (X.locHistoryLaw (n := n) K.grid b β j) ≤ ENNReal.ofReal (Jc*spinNoise (b j)) := by
        have h := hpar β b B Y₀ (by simpa only [← hN] using hsc')
          (by simpa only [← hN] using hinput.1)
          j (towerSide L t j) (towerSide L w j) hside.1 hside.2
          (by simpa only [← hN] using had) j le_rfl ((le_max_left ..).trans hBj)
          (by simpa only [← hN] using hmargin) i i.isLt ((X.per i).lift x)
        have hx : (X.per i).proj ((X.per i).lift x) = x := (X.per i).proj_lift x
        rw [hx] at h
        refine (eLpNorm_le_eLpNorm_of_exponent_le ?_).trans
          (h.trans (ENNReal.ofReal_le_ofReal ?_))
        · rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hpq
        · rw [div_eq_mul_inv, ← one_div]
          exact (mul_le_mul_of_nonneg_left hnoise.2 hCp).trans (by
            dsimp [Jc]
            nlinarith [hgj])
      have hgi : spinNoise (b (k+m)) ≤ Jc*spinNoise (b j) :=
        hnoise.1.trans (mul_le_mul_of_nonneg_right (by dsimp [Jc]; linarith) hgj)
      exact hgroup X D m (by omega) had.compatible hsteps hTests hLocal hgj hgi hch
    · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
      intro N β b B Y₀ κ C s hsetup k j hkj hj hBj t w _ _ X had hm D hTests
      let e : Sph n := ⟨EuclideanSpace.single (⟨0,by omega⟩ : Fin n) 1, by simp⟩
      have h := ((hTests 0 (Nat.zero_le _) 0).2.2.2.2.2.2.2 (fun _ => e)).1
      exact (hA' ((norm_nonneg _).trans h)).elim
  · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro N β b B Y₀ κ C s h
    have hK := h.rules hreg
    obtain ⟨_,hinput,hform,htower,_,_,_,_,hP,hH,_⟩ := h
    exact (hsetup ⟨hK,hP,hH,κ,C,hform,hinput.2.1,htower⟩).elim

end SigmaModel
