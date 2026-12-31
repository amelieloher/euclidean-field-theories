module

public import Phi44.Statements.S8b.MovingStop
public import Phi44.Statements.S8b.Shooting
public import Phi44.Statements.S8b.TunedMass
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 8.18: below the tuned mass

The wall comparison and the mean value argument follow `p.below` in
`paper/phi44.tex`, lines 2463–2465.
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs

private theorem tuned_mem_belowWalls {b Q M n : ℕ} [NeZero b] [NeZero Q]
    {θ g A Cbar K' lam : ℝ} (hg : 0 < g) (hA : 0 ≤ A) (hn : n ≤ M)
    (ht : IsTunedMass b Q M θ g Cbar K' lam) :
    lam ∈ WallSet b Q M θ g M θ n A Cbar K' n := by
  have hzero := ht.1
  refine ⟨hzero.1, ?_⟩
  intro m hm
  obtain ⟨ν, r, gm, hcoords, hlo, hhi⟩ := hzero.2 m (hm.trans hn)
  have hlo' : -(K' * couplingScale g m ^ 2) ≤ r := by simpa only [zero_mul, neg_zero, zero_sub] using hlo
  have hu : 0 ≤ couplingScale g n := by unfold couplingScale; positivity
  have ha : 0 ≤ A * couplingScale g n * (b : ℝ) ^ (2 * ((m : ℤ) - n)) :=
    mul_nonneg (mul_nonneg hA hu) (zpow_nonneg (Nat.cast_nonneg b) _)
  have hwall : -(A * couplingScale g n * (b : ℝ) ^ (2 * ((m : ℤ) - n))) - K' * couplingScale g m ^ 2
      ≤ -(K' * couplingScale g m ^ 2) := by
    simpa only [zero_sub] using sub_le_sub_right (neg_nonpos.mpr ha) (K' * couplingScale g m ^ 2)
  exact ⟨ν, r, gm, hcoords, hwall.trans hlo', hhi⟩

private theorem below_mass_gap_le {f : ℝ → ℝ} {a b x y c L u v A C : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y)
    (hf : DifferentiableOn ℝ f (Icc a b))
    (hder : ∀ t ∈ Icc a b, c / 4 * L * v ^ (-(1 / 3 : ℝ)) ≤ deriv f t)
    (hinc : f y - f x ≤ 2 * A * u) (hc : 0 < c) (hL : 0 < L) (hv : 0 < v)
    (hu : 0 ≤ u) (hA : 0 ≤ A) (hC : 8 / c ≤ C) :
    y - x ≤ C * A * L⁻¹ * u * v ^ (1 / 3 : ℝ) := by
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope f hxy
    (hf.continuousOn.mono hsub) (hf.mono (Ioo_subset_Icc_self.trans hsub))
  have hlower := hder t (hsub (Ioo_subset_Icc_self ht))
  rw [hslope, le_div_iff₀ (sub_pos.mpr hxy)] at hlower
  have hcoef : 0 < c / 4 * L * v ^ (-(1 / 3 : ℝ)) := by positivity
  have hinv : (c / 4 * L * v ^ (-(1 / 3 : ℝ))) *
      (8 / c * A * L⁻¹ * u * v ^ (1 / 3 : ℝ)) = 2 * A * u := by
    rw [Real.rpow_neg hv.le]
    field_simp [hc.ne', hL.ne', (Real.rpow_pos_of_pos hv (1 / 3 : ℝ)).ne']
    ring
  have hscaled : y - x ≤ 8 / c * A * L⁻¹ * u * v ^ (1 / 3 : ℝ) := by
    apply (mul_le_mul_iff_right₀ hcoef).mp
    rw [hinv]
    exact hlower.trans hinc
  exact hscaled.trans (by gcongr)

public theorem belowTunedMass_of (h1 : Phi44.Shooting.Stmt) (h2 : Phi44.TunedMass.Stmt) :
    Phi44.BelowTunedMass.Stmt := by
  unfold Shooting.Stmt at h1
  unfold TunedMass.Stmt at h2
  unfold BelowTunedMass.Stmt
  filter_upwards [h1, h2] with ϱ h1 h2
  filter_upwards [h1, h2] with κ h1 h2
  filter_upwards [h1, h2] with δ h1 h2
  filter_upwards [h1, h2] with Λ h1 h2
  filter_upwards [h1, h2] with ϱ' h1 h2
  filter_upwards [h1, h2, eventually_ge_atTop (3 : ℕ)] with b h1 h2 hb
  intro _ hodd
  filter_upwards [h1 hodd, h2 hodd] with θ h1 h2
  filter_upwards [h1, h2] with Λ' h1 h2
  filter_upwards [h1, h2] with ς h1 h2
  intro Q _ hQ
  filter_upwards [h1 Q hQ, h2 Q hQ] with K h1 h2
  obtain ⟨c, hc, Cs, hCs, T, _, hshoot⟩ := h1
  obtain ⟨ct, hct, Ct, hCt, htune⟩ := h2
  -- One constant for the shooting bound, the window, and the mass gap.
  let C := max Cs (max (2 / c ^ 2) (8 / c))
  have hCsC : Cs ≤ C := le_max_left _ _
  have hwinC : 2 / c ^ 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hslopeC : 8 / c ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, hc, C, hCs.trans_le hCsC, ?_⟩
  intro A hA
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  filter_upwards [eventually_ge_atTop (T A), htune] with Cbar hbar htune
  filter_upwards [hshoot A hA0 Cbar hbar, htune, eventually_ge_atTop (0 : ℝ)] with K' hshoot htune hK'
  -- The tuned margin is at most `Ct ^ 3 * u_n ^ 2` and `u_n ≤ g`.
  have hgsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, g ∈ Ioo (0 : ℝ) (Ct ^ 3)⁻¹ :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hshoot, htune, hgsmall] with g hshoot htune hg
  have hgpos : 0 < g := hg.1
  have hu_pos (m : ℕ) : 0 < couplingScale g m := by unfold couplingScale; positivity
  have hu_le (m : ℕ) : couplingScale g m ≤ g := by
    unfold couplingScale
    calc
      (g⁻¹ + m)⁻¹ ≤ (g⁻¹)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).2 (le_add_of_nonneg_right (Nat.cast_nonneg _))
      _ = g := inv_inv _
  intro M n hn hnM
  let s := Stop.last b θ M (hn.trans hnM) hb hodd hQ.1
  obtain ⟨α, β, α', β', _, hα, hβ, hWalls, hUnique, hshoot⟩ := hshoot M s n hnM
  have hOpen : Icc α β ⊆ Ioo α' β' := fun _ h => ⟨hα.trans_le h.1, h.2.trans_lt hβ⟩
  obtain ⟨ν, r, gm, hcoord⟩ := hUnique.exists_isFlowCoords
  obtain ⟨hwindow, hmono, himage, hbounds⟩ := hshoot ν r gm hcoord
  have hroot (mass : ℝ) :
      IsBelowMass b Q M θ g n A Cbar K' mass ↔
        mass ∈ Icc α β ∧ r n mass = -(A * couplingScale g n) := by
    constructor
    · rintro ⟨hwall, ν', gm', hco⟩
      have hm : mass ∈ Icc α β := hWalls ▸ hwall
      have heq : (ν n mass, r n mass, gm n mass) = (ν', -(A * couplingScale g n), gm') :=
        (hUnique n le_rfl mass (hOpen hm)).unique (hcoord n le_rfl mass (hOpen hm)) hco
      exact ⟨hm, congrArg (fun co : ℝ × ℝ × ℝ => co.2.1) heq⟩
    · rintro ⟨hm, hr⟩
      refine ⟨hWalls.symm ▸ hm, ν n mass, gm n mass, ?_⟩
      rw [← hr]
      exact hcoord n le_rfl mass (hOpen hm)
  have hw : 0 ≤ K' * couplingScale g n ^ 2 := mul_nonneg hK' (sq_nonneg _)
  have htarget : -(A * couplingScale g n) ∈ r n '' Icc α β := by
    rw [himage]
    exact ⟨sub_le_self _ hw, (neg_nonpos.mpr (mul_nonneg hA0 (hu_pos n).le)).trans hw⟩
  obtain ⟨mass, hm, hr⟩ := htarget
  refine ⟨⟨mass, (hroot mass).2 ⟨hm, hr⟩, ?_⟩, ?_⟩
  · intro l hl
    obtain ⟨hl, hrl⟩ := (hroot l).1 hl
    exact hmono.injOn hl hm (hrl.trans hr.symm)
  intro x hx lamM hM
  obtain ⟨hx, hrx⟩ := (hroot x).1 hx
  have hy : lamM ∈ Icc α β := hWalls ▸ tuned_mem_belowWalls hgpos hA0 hnM hM
  obtain ⟨p, q, hp, hq, htUnique, htune⟩ := (htune M s).2 lamM hM
  obtain ⟨νt, rt, gmt, htcoord⟩ := htUnique.exists_isFlowCoords
  obtain ⟨_, _, _, _, htbound⟩ := htune νt rt gmt htcoord
  obtain ⟨_, _, hmargin, hgtlo, hgthi, _, _⟩ := htbound n hnM
  have hragree : r n lamM = rt n lamM := by
    have heq : (ν n lamM, r n lamM, gm n lamM) = (νt n lamM, rt n lamM, gmt n lamM) :=
      (hUnique n le_rfl lamM (hOpen hy)).unique (hcoord n le_rfl lamM (hOpen hy))
        (htcoord n hnM lamM ⟨hp, hq⟩)
    exact congrArg (fun co : ℝ × ℝ × ℝ => co.2.1) heq
  have hmargin' : |r n lamM| < A * couplingScale g n := by
    have htpos : 0 ≤ gmt n lamM := (div_nonneg hct.le (by positivity)).trans hgtlo
    have hgthi' : gmt n lamM ≤ Ct * couplingScale g n := by
      simpa only [couplingScale, div_eq_mul_inv] using hgthi
    have hsquare : gmt n lamM ^ 2 ≤ (Ct * couplingScale g n) ^ 2 :=
      pow_le_pow_left₀ htpos hgthi' 2
    have hsmall : Ct ^ 3 * couplingScale g n < 1 := by
      rw [mul_comm, ← lt_div_iff₀ (pow_pos hCt 3), one_div]
      exact (hu_le n).trans_lt hg.2
    calc
      |r n lamM| = |rt n lamM| := by rw [hragree]
      _ ≤ Ct * gmt n lamM ^ 2 := hmargin
      _ ≤ Ct * (Ct * couplingScale g n) ^ 2 := mul_le_mul_of_nonneg_left hsquare hCt.le
      _ = (Ct ^ 3 * couplingScale g n) * couplingScale g n := by ring
      _ < 1 * couplingScale g n := mul_lt_mul_of_pos_right hsmall (hu_pos n)
      _ ≤ A * couplingScale g n := mul_le_mul_of_nonneg_right hA (hu_pos n).le
  have hxy : x < lamM := by
    apply (hmono.lt_iff_lt hx hy).mp
    rw [hrx]
    exact (neg_lt_neg hmargin').trans_le (neg_abs_le _)
  have hinc : r n lamM - r n x ≤ 2 * A * couplingScale g n := by
    rw [hrx]
    have h := (le_abs_self (r n lamM)).trans hmargin'.le
    linarith only [h]
  have hdiff : DifferentiableOn ℝ (r n) (Icc α β) :=
    ((hwindow n le_rfl).2.1.differentiableOn (by decide)).mono hOpen
  have hder t (ht : t ∈ Icc α β) :
      c / 4 * ((b : ℝ) ^ n) ^ 2 * (1 + g * n) ^ (-(1 / 3 : ℝ)) ≤ deriv (r n) t := by
    obtain ⟨_, _, hz, _, hd, _, _, _⟩ := (hbounds t ht).2.2 n le_rfl
    calc
      _ = 1 / 4 * ((b : ℝ) ^ n) ^ 2 * (c * (1 + g * n) ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hz (by positivity)).trans hd
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hv : 0 < 1 + g * (n : ℝ) := by positivity
  have hgap := below_mass_gap_le hx hy hxy hdiff hder hinc hc (by positivity) hv
    (hu_pos n).le hA0 hslopeC
  refine ⟨sub_pos.mpr hxy, hgap, ?_, ?_⟩
  · intro m hm y hy
    have hy' : y = x := mem_singleton_iff.mp hy
    subst y
    exact hUnique m hm x (hOpen hx)
  · intro ν' r' gm' hco
    have hagree m (hm : m ≤ n) :
        (ν' m x, r' m x, gm' m x) = (ν m x, r m x, gm m x) :=
      (hUnique m hm x (hOpen hx)).unique (hco m hm x (mem_singleton x)) (hcoord m hm x (hOpen hx))
    have hvalues m (hm : m ≤ n) : ν' m x = ν m x ∧ r' m x = r m x ∧ gm' m x = gm m x := by
      simpa only [Prod.mk.injEq] using hagree m hm
    obtain ⟨_, hrn, hgmn⟩ := hvalues n le_rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨hν, hr, hgm⟩ := hvalues m hm
      rw [hν, hr, hgm]
      have hw := (hwindow m hm).2.2.2 x (hOpen hx)
      have ha : A * (b : ℝ) ^ (2 * ((m : ℤ) - n)) * (g⁻¹ + n)⁻¹ =
          A * couplingScale g n * (b : ℝ) ^ (2 * ((m : ℤ) - n)) := by unfold couplingScale; ring
      rw [ha]
      obtain ⟨ha, hadm, hcoords, hrem, hgpos, hgle, hνbound, hrbound⟩ := hw
      have hK : 2 * K' / c ^ 2 ≤ C * K' := by
        rw [show 2 * K' / c ^ 2 = 2 / c ^ 2 * K' by ring]
        exact mul_le_mul_of_nonneg_right hwinC hK'
      have hKgm := mul_le_mul_of_nonneg_right hK (sq_nonneg (gm m x))
      exact ⟨ha, hadm, hcoords, hrem.mono _ _ _ hKgm, hgpos, hgle, hνbound,
        hrbound.trans (add_le_add hKgm le_rfl)⟩
    · rw [hrn, hrx, couplingScale, div_eq_mul_inv]
    · rw [hgmn, div_eq_mul_inv]
      exact ((hbounds x hx).2.2 n le_rfl).1
    · rw [hgmn, div_eq_mul_inv]
      exact (((hbounds x hx).2.2 n le_rfl).2.1).trans
        (mul_le_mul_of_nonneg_right hCsC (hu_pos n).le)

end Phi44.Proofs
