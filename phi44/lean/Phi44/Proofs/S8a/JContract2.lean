module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S8a.JContract2.Local
import Phi44.Proofs.S8a.JContract2.Moment
import Phi44.Proofs.Closed.ProofsClosedReferenceZ4Limit
import Phi44.Proofs.S7.Capacity.Weighted
import Phi44.Proofs.S7.RefZ4Limit.Geometry

/-!
# Lemma 8.9(ii): the two-index contraction

Local cancellation gives line 1960. The uniform multiplier bound and the
direct exponential bound give the interpolation in line 1995. For the
second moment, the lattice estimate is transported to the torus with the
wrapping error of line 2001.
-/

open Matrix Finset Filter
open scoped Matrix Topology

namespace Phi44.Proofs

open JContract2

private theorem interpolate_entries {b d K ε u : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hu : 0 ≤ u) (hsmall : u ≤ K * (b^2)⁻¹ * ε)
    (hdecay : u ≤ K * b^2 * ε * Real.exp d) :
    u ≤ K * ((b^3)⁻¹).sqrt * ε * Real.exp (d / 8) := by
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
  have he : Real.exp (d / 8)^8 = Real.exp d := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs : ((b^3)⁻¹).sqrt^8 = (b^3)⁻¹ ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul,
      Real.sq_sqrt (by positivity : 0 ≤ (b^3)⁻¹)]
  calc
    u^8 = u^7 * u := pow_succ _ _
    _ ≤ (K * (b^2)⁻¹ * ε)^7 * (K * b^2 * ε * Real.exp d) :=
      mul_le_mul (pow_le_pow_left₀ hu hsmall _) hdecay hu (by positivity)
    _ = _ := by
      simp only [mul_pow, he, hs]
      field_simp

private theorem row_from_entry {N : ℕ} [NeZero N] (G : Matrix (TorusSite N) (TorusSite N) ℝ)
    {r a K B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y, |G x y| ≤ B * Real.exp (-(a + r) * torusDist x y))
    (hm : ∀ x : TorusSite N, ∑ y, Real.exp (-a * torusDist x y) ≤ K) (x : TorusSite N) :
    ∑ y, Real.exp (r * torusDist x y) * |G x y| ≤ K * B := by
  calc
    _ ≤ ∑ y, B * Real.exp (-a * torusDist x y) := by
      apply sum_le_sum
      intro y _
      refine (mul_le_mul_of_nonneg_left (h x y) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by rw [← mul_sum, mul_comm K B]; exact mul_le_mul_of_nonneg_left (hm x) hB

private theorem wrapping_mass {b N a t : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hsize : 1 ≤ t * (b*N)^2) :
    Real.exp (-a * N) ≤ (24 / a^4 * b^4) * t^2 := by
  have h := Real.pow_div_factorial_le_exp (a * N) (mul_nonneg ha.le hN.le) 4
  norm_num [Nat.factorial] at h
  have hp : 0 < (a * N)^4 / 24 := by positivity
  have he := (inv_le_inv₀ (Real.exp_pos _) hp).mpr h
  rw [← Real.exp_neg, inv_div, mul_pow] at he
  have hh : N⁻¹ ^ 2 ≤ t * b^2 := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hN _), mul_assoc, ← mul_pow]
    exact hsize
  have hN4 : N⁻¹ ^ 4 ≤ (t * b^2)^2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hh _
  calc
    _ ≤ 24 / (a^4 * N^4) := by simpa only [neg_mul] using he
    _ = (24 / a^4) * N⁻¹ ^ 4 := by rw [div_mul_eq_div_div, inv_pow, div_eq_mul_inv (24 / a^4)]
    _ ≤ (24 / a^4 * b^4) * t^2 :=
      (mul_le_mul_of_nonneg_left hN4 (by positivity)).trans_eq (by ring)

/-- Lemma 8.9(ii), from the eight named inputs. -/
public theorem jContractionPartII_of (h1 : Phi44.GaussianReference.Stmt) (h2 : Phi44.GaussianReference.alias.Stmt)
    (h3 : Phi44.ReferenceSymbols.Stmt) (h4 : Phi44.ReferenceChain.Stmt)
    (h5 : Phi44.ReferenceChain.compose.Stmt) (h6 : Phi44.TorusFourier.Stmt)
    (h7 : Phi44.BlockAverage.adjointPlaneWave.Stmt) (_h8 : Phi44.TorusPoissonSummation.Stmt) :
    Phi44.JContraction.partII.Stmt := by
  let hv : ReferenceZ4.limit.Stmt := Phi44.Proofs.Closed.referenceZ4Limit
  obtain ⟨c, hc, K, hK, hlocal⟩ := local_bounds h1 h5
  obtain ⟨a, ha, A, hA, hlattice⟩ := lattice_link_profile hv h1 h5
  obtain ⟨_, _, S, hS, hsymbols⟩ := h3
  obtain ⟨W, hW, hwrap⟩ := coef_periodized_secondMoment_exp (show 0 < a / 2 by positivity)
  obtain ⟨D, hD, hmass⟩ := capacity_exp_mass (show 0 < c / 64 by positivity)
  have hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < c / 64 :=
    (eventually_lt_nhds (show (0 : ℝ) < c / 64 by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), hn] with r hr hrc
  change 0 < r at hr
  let L := 24 / r^4 * S^2
  let U := max K L
  let C := D * max (4 * K / r) U
  have hU : 0 ≤ U := hK.le.trans (le_max_left _ _)
  have hC : 0 < C := mul_pos hD (lt_of_lt_of_le hK ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨C, hC, ?_⟩
  obtain ⟨B, hB⟩ := exists_nat_ge (max (4 * c / r) (a / (2 * r)))
  filter_upwards [eventually_ge_atTop (max 3 B)] with b hb
  intro _ ho
  have hb₃ : 3 ≤ b := (le_max_left _ _).trans hb
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hbig := hB.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hb))
  have hlarge : 4 * (c / (b : ℝ)) ≤ r := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hb₀).mpr (by
      have hh := (div_le_iff₀ hr).mp ((le_max_left _ _).trans hbig)
      simpa only [mul_comm (b : ℝ)] using hh)
  have hlarge' : a / (2 * b : ℝ) ≤ r := by
    apply (div_le_iff₀ (show 0 < (2 * b : ℝ) by positivity)).mpr
    have hh := (div_le_iff₀ (show 0 < 2 * r by positivity)).mp
      ((le_max_right _ _).trans hbig)
    linarith only [hh, show (b : ℝ) * (2 * r) = r * (2 * b) by ring]
  let V := (A / b)^2 * ∑' u : Site, Real.exp (-(a / (2 * b : ℝ)) * siteNorm u)
  let Q := 2 * (768^2 * L * (1 + (b : ℝ)^4)) * (b : ℝ)^4
  let E := 24 / (a / 2 / 4)^4 * (b : ℝ)^4
  have hV : 0 ≤ V := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have hQ : 0 ≤ Q := by dsimp [Q, L]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨1 + Q + W * V * E, by positivity, ?_⟩
  intro N _ hN m ν hν t ht hsize ε F htrans hzero hF
  let J := refJ b m N ν t
  let G := Jᵀ * F * J
  have hε := (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hF 0)
  obtain ⟨hraw, hcancel⟩ := hlocal r hr b hb₃ ho hlarge N hN m ν t hν ht ε F hF
  constructor
  · intro x
    have hentry (x y : TorusSite N) :
        |G x y| ≤ (4*K/r * b * ε) * Real.exp (-(c / 64 + r) * torusDist x y) := by
      refine (hcancel htrans hzero x y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith only [hrc, hc]) (Real.sqrt_nonneg _)
    have hc' : D * (4*K/r) ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
    refine (row_from_entry G (by positivity) hentry (hmass N) x).trans ?_
    calc
      _ = (D * (4*K/r)) * (b * ε) := by ring
      _ ≤ C * (b * ε) := mul_le_mul_of_nonneg_right hc' (mul_nonneg hb₀.le hε)
      _ = _ := by ring
  · intro hsym hm₂
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have ht' : t ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
    have hsymbol (q) (hq : q ∈ momentumBox) : refSymbol b m ν t q ≤ S / ((∑ i, q i^2) + t) :=
      ((hsymbols b hb₃ ho m ν hν).1 t ⟨ht.1.le, ht'.2⟩ q hq (Or.inl ht.1)).2.1
    have hper := lift_period_original F htrans hsym
    constructor
    · intro x
      have hentry (x y : TorusSite N) :
          |G x y| ≤ (U * ((b : ℝ)^3)⁻¹.sqrt * ε) *
            Real.exp (-(c / 64 + r) * torusDist x y) := by
        have hsmall := spectral_entry_bound h2 h4 h6 h7 hb₃ ho hN m hν ht.1 hS.le hr
          hsymbol F hsym hzero hm₂ (hF 0) x y
        rw [hper] at hsmall
        refine (interpolate_entries (d := -(c / 4) * torusDist x y) hb₀ hU hε (abs_nonneg _)
          (hsmall.trans ?_) ((hraw x y).trans ?_)).trans ?_
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hε
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hε) (by positivity)
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have hd : 0 ≤ torusDist x y := Real.sqrt_nonneg _
          nlinarith only [mul_le_mul_of_nonneg_right hrc.le hd]
      refine (row_from_entry G (by positivity) hentry (hmass N) x).trans ?_
      have hc' : D * U ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) hD.le
      calc
        _ = (D * U) * (((b : ℝ)^3)⁻¹.sqrt * ε) := by ring
        _ ≤ C * (((b : ℝ)^3)⁻¹.sqrt * ε) :=
          mul_le_mul_of_nonneg_right hc' (mul_nonneg (Real.sqrt_nonneg _) hε)
        _ = _ := by ring
    · let H := latticeContraction b m ν t (liftKernel F)
      have hJ := hlattice b hb₃ ho m ν t hν ht
      have hJs (z : Site) : Summable (fun u => refJZ4 b m ν t u z) :=
        ((refZ4_exp_summable (show 0 < a / (b : ℝ) by positivity) ((b : ℤ) • z)).mul_left
          (A / b : ℝ)).of_norm_bounded (fun u => by rw [Real.norm_eq_abs]; exact hJ u z)
      have hw := lift_weighted F (hF 0)
      have hKs : Summable (fun z => |liftKernel F z|) :=
        hw.1.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z =>
          le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg hr.le (Real.sqrt_nonneg _))))
      have hH (z : Site) : |H z| ≤ (V * ε) * Real.exp (-(a / 2) * siteNorm z) :=
        (lattice_contraction_bound m ν t ha hA.le hlarge' hJ _ hw.1 hw.2 z).2
      have hperiod (y : TorusSite N) : HasSum (fun w : Site => H (torusLift y + (N : ℤ) • w))
          (G 0 y) := by
        have hh := lattice_periodize hv hb₃ ho hN m hν ht' F hJs hKs y
        rwa [hper] at hh
      have hdiff := hwrap N H G (V * ε) (mul_nonneg hV hε) hH hperiod
      have hm := lattice_moment hv h2 h4 h6 h7 hb₃ ho m hν ht' hS.le hr hsymbol F hsym hzero hm₂
        (hF 0) hJs hKs (show 0 < a / 2 by positivity) hH
      have hd : Real.exp (-(a / 2 / 4) * N) ≤ E * t^2 :=
        wrapping_mass (Nat.cast_pos.mpr (NeZero.pos N)) (by positivity)
          (by simpa only [Nat.cast_mul] using hsize)
      change |secondMoment G| ≤ _
      calc
        _ ≤ |secondMoment G - secondMomentZ4 H| + |secondMomentZ4 H| := by
          simpa only [sub_add_cancel] using abs_add_le (secondMoment G - secondMomentZ4 H) (secondMomentZ4 H)
        _ ≤ W * (V * ε) * (E * t^2) + Q * t^2 * ε :=
          add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hd (by positivity))) hm
        _ ≤ _ := by nlinarith only [show 0 ≤ t^2 * ε by positivity]

end Phi44.Proofs
