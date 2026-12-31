module

public import Phi44.Proofs.S8b.Shoot.IntervalState
public import Phi44.Proofs.S8b.Shoot.EntryStart
import Phi44.Proofs.S8b.Shoot.EntryInterval
import Phi44.Proofs.S8b.Shoot.EntryScalars
import Phi44.Proofs.S8b.Shoot.WindowNeighborhood
import Phi44.Proofs.S8b.Shoot.EntryNormalization
import Phi44.Proofs.S8b.Shoot.StopGeometry
import Mathlib.Tactic.Linarith

/-! Initial shooting interval and all of the estimates of the induction
at level zero (paper lines 2280–2297). -/

namespace Phi44.Proofs

open Set MeasureTheory Finset

/-- Assemble the entry interval using the fitted equation and entry
admissibility at half the final size coefficient. -/
public theorem shooting_initial
    (hs : FirstObservationPosterior.site.Stmt) (hc : JointCumulant.hasDerivWithinAt_family.Stmt)
    (havg : FlowGaussianAverages.Stmt) (hbare : FlowBareDerivative.Stmt) :
    ∃ D ≥ 1, ∀ (b Q M : ℕ) [NeZero b] [NeZero Q] (cst : AdmConstants) (s : Stop b cst.θ M),
      IsDepthRatio b cst.θ Q →
      0 < cst.ϱ' → 0 ≤ cst.Λ' → 0 ≤ cst.ς → cst.θ ≤ 1 / 4 →
      ∀ (g K A Cbar K' c C ε₀ E : ℝ) (i : ℕ),
      0 < g → g ≤ 1 → 0 < K → 0 ≤ A → 4 * (A + 1) + 2 * D ≤ Cbar →
      0 < K' → K' * g ^ 2 ≤ g → 0 < c → c ≤ 1 / 4 → 4 * D + 4 ≤ C →
      2 * Cbar * g ≤ 1 / 4 → D * g ≤ 1 / 100 →
      (D + 4 * Cbar) * g ≤ ε₀ → K * √(2 * g) ≤ 1 →
      let K'' := 2 * K' / c ^ 2
      let A' := max A 1 / c
      let t := s.sched 0
      let N := levelSide Q b M 0
      let S := Ioo (bandCentre t - 2 * Cbar * g) (bandCentre t + 2 * Cbar * g)
      let H (l : ℝ) := flowEnergy b Q M l g 0
      4 * D ≤ K'' →
      (∀ l ∈ S, IsAdmissible cst b 0 N (K / 2 * √g) (H l)) →
      (∀ l ∈ S, CoordsSetting b 0 N cst.θ t (H l) →
        (∀ ν ∈ Icc (1 / 2 : ℝ) 2, coordPsi b 0 N t (H l) ν = 0 →
          ∀ xs : Fin 6 → TorusSite N,
            Integrable (fun φ => derivEntry 6 (H l) φ xs) (refLaw b 0 N ν t)) →
        (∀ x y, |coordB b 0 N t (H l) 1 x y| ≤ ε₀ * env cst.ϱ' 1 ![x, y]) →
        DerivBound cst.ϱ' 4 (H l) ε₀ →
        ∃! c : ℝ × ℝ × ℝ, IsCoords b 0 N cst.θ t (H l) c.1 c.2.1 c.2.2) →
      Nonempty (ShootingInterval (Q := Q) s cst g K K' K'' A A' Cbar c C E i 0) ∧
      ∀ j, WallSet b Q M cst.θ g s.n s.θ' i A Cbar K' j =
        WallSet b Q M cst.θ g s.n s.θ' i A (4 * (A + 1) + 2 * D) K' j := by
  obtain ⟨D, hD, hstart⟩ := shooting_entry_start hs hc havg hbare
  refine ⟨D, hD, ?_⟩
  intro b Q M _ _ cst s hQ hϱ hΛ hς hθ g K A Cbar K' c C ε₀ E i hg hg₁ hK hA hCb
    hK' hKg hc₀ hc₁ hC hbuf hsmall hsmall' hε K'' A' t N S H hK'' hAdm hFit
  have hb : 1 < b := by have := s.three_le_b; omega
  have ht := shooting_sched_mem s (Nat.zero_le s.n)
  have ht' : t ∈ Ioc (0 : ℝ) (1 / 4) := ⟨ht.1, ht.2.trans hθ⟩
  have hCb₀ : 0 < Cbar := by linarith only [hCb, hA, hD]
  obtain ⟨hC1r, hC1G, hentry⟩ := hstart b Q M cst s.three_le_b s.odd_b hQ.2.2.1 hϱ hΛ hς hθ
    t g K Cbar ε₀ ht (s.one_le_sched_mul_sq hQ (Nat.zero_le M)) hg hg₁ hK hCb₀ hbuf hsmall
    hsmall' hε hAdm hFit
  let ν (_ : ℕ) (_ : ℝ) : ℝ := 1
  let r (_ : ℕ) (l : ℝ) := shootEntryAvg b N t g 2 l - t
  let gm (_ : ℕ) (l : ℝ) := shootEntryAvg b N t g 4 l / 6
  have hu : UniqueFlowCoords b Q M cst.θ g s.sched 0 S := by
    intro m hm l hl
    have he : m = 0 := Nat.le_zero.mp hm
    subst m
    exact (hentry l hl).1
  have hco : IsFlowCoords b Q M cst.θ g s.sched 0 S ν r gm := by
    intro m hm l hl
    have he : m = 0 := Nat.le_zero.mp hm
    subst m
    exact (hentry l hl).2.2.1
  have hz0 (l : ℝ) : zCoord b 0 (ν 0) (r 0) l = deriv (r 0) l := by
    simp [zCoord, ν]
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hS : S ⊆ Ioo (-1 : ℝ) 1 :=
    Ioo_subset_Icc_self.trans (shooting_entry_band_inside ht.1.le ht'.2 hbuf)
  have hder (l : ℝ) (hl : l ∈ S) : (1 / 2 : ℝ) ≤ deriv (r 0) l :=
    (hentry l hl).2.2.2.2.2.2.2.2.1
  have happ (l : ℝ) (hl : l ∈ S) : |r 0 l - ((1 + l / 64)⁻¹ * l - t)| ≤ D * g :=
    (hentry l hl).2.2.2.2.2.2.1
  have hsch : s.sched = schedAt b s.n s.θ' := funext s.sched_eq
  obtain ⟨α, β, hα, hαβ, hβ, hwall, hmono, him, hband⟩ := shooting_entry_interval hb hg hA hD₀ hK' hCb hKg
    (ν := ν) (r := r) (gm := gm) (n := s.n) (θ' := s.θ') (i := i) (M := M)
    (by simpa only [← s.sched_eq] using ht') (by simpa only [← s.sched_eq] using hbuf)
    (by rw [← hsch]; exact hu) (by rw [← hsch]; exact hco)
    (by simpa only [← s.sched_eq] using hC1r) (by simpa only [← s.sched_eq] using hder)
    (by simpa only [← s.sched_eq] using happ)
  rw [← s.sched_eq] at hα hβ
  have hI : Icc α β ⊆ S := by
    intro l hl
    change bandCentre t - 2 * Cbar * g < l ∧ l < bandCentre t + 2 * Cbar * g
    exact ⟨by linarith only [hα, hl.1, mul_pos hCb₀ hg], by linarith only [hβ, hl.2, mul_pos hCb₀ hg]⟩
  let a := shootAllowance b g A i 0
  obtain ⟨ha₀, ha⟩ := shooting_allowance_bounds hb (Nat.zero_le i) hg hA
  rw [shooting_couplingScale_zero] at ha
  have hgLow (l : ℝ) (hl : l ∈ S) : (9 / 10 : ℝ) * g ≤ gm 0 l :=
    (le_div_iff₀ hg).mp (by linarith only [(abs_le.mp (hentry l hl).2.2.2.2.2.2.2.1).1])
  have hgHigh (l : ℝ) (hl : l ∈ S) : gm 0 l ≤ (11 / 10 : ℝ) * g :=
    (div_le_iff₀ hg).mp (by linarith only [(abs_le.mp (hentry l hl).2.2.2.2.2.2.2.1).2])
  have hGpos (l : ℝ) (hl : l ∈ S) : 0 < gm 0 l := by linarith only [hgLow l hl, hg]
  have hK''₀ : 0 < K'' := lt_of_lt_of_le (by linarith only [hD]) hK''
  have hrl (l : ℝ) (hl : l ∈ Icc α β) : |r 0 l| ≤ a + K' * g ^ 2 := by
    have hmem : l ∈ WallSet b Q M cst.θ g s.n s.θ' i A Cbar K' 0 := hwall ▸ hl
    obtain ⟨v, q, G, hcoords, hlo, hhi⟩ := hmem.2 0 le_rfl
    have hEq : (v, q, G) = (ν 0 l, r 0 l, gm 0 l) :=
      (hu 0 le_rfl l (hI hl)).unique (by simpa only [s.sched_eq] using hcoords) (hco 0 le_rfl l (hI hl))
    have hrq : q = r 0 l := congrArg (fun c : ℝ × ℝ × ℝ => c.2.1) hEq
    rw [hrq, shooting_couplingScale_zero] at hlo hhi
    change -a - K' * g ^ 2 ≤ r 0 l at hlo
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi, show 0 ≤ a from ha₀]⟩
  have hstrict (l : ℝ) (hl : l ∈ Icc α β) :
      0 < gm 0 l ∧ gm 0 l < 2 * g ∧ |ν 0 l - 1| < 1 / 4 ∧
        |r 0 l| < K'' * gm 0 l ^ 2 + a ∧ a < A' * gm 0 l := by
    have hgl := hgLow l (hI hl)
    have hgu := hgHigh l (hI hl)
    have hcg : c * g < gm 0 l := by nlinarith only [hgl, hc₁, hg, mul_le_mul_of_nonneg_right hc₁ hg.le]
    have hsq := pow_lt_pow_left₀ hcg (by positivity) (by decide : (2 : ℕ) ≠ 0)
    have he : K'' * (c * g) ^ 2 = 2 * K' * g ^ 2 := by dsimp [K'']; field_simp [hc₀.ne']
    have hq := mul_lt_mul_of_pos_left hsq hK''₀
    rw [he] at hq
    have hM : 0 < max A 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hma : max A 1 * g < A' * gm 0 l := by
      have hh := (lt_div_iff₀ hc₀).mpr (show g * c < gm 0 l by simpa only [mul_comm] using hcg)
      dsimp [A']
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm c⁻¹] using mul_lt_mul_of_pos_left hh hM
    exact ⟨hGpos l (hI hl), by linarith only [hgu, hg], by simp [ν],
      by linarith only [hrl l hl, hq, mul_pos hK' (sq_pos_of_pos hg)],
      (ha.trans (mul_le_mul_of_nonneg_right (le_max_left A 1) hg.le)).trans_lt hma⟩
  obtain ⟨lo, hi, hlo, hhi, hlo₀, hhi₁, hs', hnum⟩ := shooting_window_neighborhood
    hαβ.le isOpen_Ioo hS hI continuousOn_const hC1r.continuousOn hC1G.continuousOn hstrict
  refine ⟨?_, hband⟩
  refine ⟨⟨α, β, lo, hi, ν, r, gm, hαβ, hlo, hhi, hlo₀, hhi₁, hwall,
    (fun m hm l hl => hu m hm l (hs' hl)), (fun m hm l hl => hco m hm l (hs' hl)), ?_, ?_, ?_,
    hmono, (by rw [shooting_couplingScale_zero]; exact him), ?_, ?_, ?_⟩⟩
  · intro m hm
    have he : m = 0 := Nat.le_zero.mp hm
    subst m
    exact ⟨contDiffOn_const, hC1r.mono hs', hC1G.mono hs'⟩
  · intro m hm l hl
    have he : m = 0 := Nat.le_zero.mp hm
    subst m
    obtain ⟨_, had, hco', hrem, _⟩ := hentry l (hs' hl)
    obtain ⟨hgp, hgu, hνl, hrl, _⟩ := hnum l hl
    have gde := hgLow l (hs' hl)
    have hrm : D * g ^ 2 ≤ K'' * gm 0 l ^ 2 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (9 / 10 : ℝ) * g) gde 2
      have hh' := mul_le_mul_of_nonneg_left hh hK''₀.le
      have hh'' := mul_le_mul_of_nonneg_right hK'' (sq_nonneg ((9 / 10 : ℝ) * g))
      nlinarith only [hh', hh'', mul_nonneg hD₀ (sq_nonneg g)]
    exact ⟨ha₀, had, hco', hrem.mono b 0 N hrm, hgp, hgu.le, hνl.le, hrl.le⟩
  · intro m hm _ l hl
    have he : m = 0 := Nat.le_zero.mp hm
    subst m
    exact (hnum l hl).2.2.2.2.le
  · intro l hl
    have h := hentry l (hI hl)
    obtain ⟨_, _, _, _, _, _, hrap, hGerr, hzlo, hzhi, hzerr, hGapp⟩ := h
    rw [hz0]
    refine ⟨rfl, hGerr, hzlo, hzhi, ?_⟩
    exact (shooting_entry_normalization ⟨(hS (hI hl)).1.le, (hS (hI hl)).2.le⟩ ht.1.le hg hD₀ ha₀
      ((hrl l hl).trans (add_le_add_right hKg a)) hrap hGapp hzerr).trans
      (mul_le_mul_of_nonneg_right hC (add_nonneg (add_nonneg hg.le ht.1.le) ha₀))
  · intro l hl m hm
    have he : m = 0 := Nat.le_zero.mp hm
    subst m
    obtain ⟨_, _, _, _, hdiff, hrem, _, _, hzlo, hzhi, _, _⟩ := hentry l (hI hl)
    have hgl := hgLow l (hI hl)
    have hgu := hgHigh l (hI hl)
    have hC₂ : 2 ≤ C := by linarith only [hC, hD]
    have hE : D * g ≤ K'' * gm 0 l * deriv (r 0) l := by
      have hh := mul_le_mul hgl hzlo (by norm_num : (0 : ℝ) ≤ 1 / 2) (hGpos l (hI hl)).le
      have hh' := mul_le_mul_of_nonneg_left hh hK''₀.le
      have hh'' := mul_le_mul_of_nonneg_right hK'' (show 0 ≤ (9 / 10 : ℝ) * g * (1 / 2) by positivity)
      nlinarith only [hh', hh'', mul_nonneg hD₀ hg.le]
    rw [hz0, shooting_couplingScale_zero]
    simp only [Nat.cast_zero, mul_zero, add_zero, Real.one_rpow, mul_one, pow_zero, one_pow]
    refine ⟨by nlinarith only [hgl, hg, mul_le_mul_of_nonneg_right hc₁ hg.le],
      by nlinarith only [hgu, hg, mul_le_mul_of_nonneg_right hC₂ hg.le],
      by linarith only [hgu, hg], by linarith only [hzlo, hc₁], hzhi.trans hC₂,
      by linarith only [hzlo], by linarith only [hzlo], hdiff, hrem.mono b 0 N hE⟩
  · intro l _ k hk
    omega

end Phi44.Proofs
