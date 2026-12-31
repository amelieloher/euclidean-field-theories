module

public import Phi44.Proofs.S8a.JContract2.Lift
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8a.JContract.Profile
import Phi44.Proofs.S8b.Coef.ShortPeriodization
import Phi44.Proofs.S7.RefZ4Kernels.Volume

/-!
# Lattice contraction and periodization

The construction in line 1997 is absolutely summable using the link profile.
The finite contraction is obtained by periodizing the two columns and then
moving the periods of the middle kernel to the second column.
-/

open Matrix Finset Filter
open scoped Matrix Topology

namespace Phi44.Proofs.JContract2

variable {b M N : ℕ} [NeZero b] [NeZero M] [NeZero N]

/-- Passing the adjacent-level profile to the lattice. -/
public theorem lattice_link_profile (hv : ReferenceZ4.limit.Stmt)
    (h1 : GaussianReference.Stmt) (h5 : ReferenceChain.compose.Stmt) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ m ν t, ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
        t ∈ Set.Ioc (0 : ℝ) ((b : ℝ)^2)⁻¹ → ∀ u z : Site,
        |refJZ4 b m ν t u z| ≤ A / b * Real.exp (-(c / b) * siteNorm (u - (b : ℤ) • z)) := by
  obtain ⟨c, hc, A, hA, hp⟩ := JContract.linkProfile h1 h5
  refine ⟨c, hc, A, hA, ?_⟩
  intro b _ hb ho m ν t hν ht u z
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ht' : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
  apply le_of_tendsto (RefZ4Volume.link hv hb ho m hν ht' u z).abs
  filter_upwards [RefZ4Volume.scale_dist_eventually b u z] with n hn
  have hh := (hp b hb ho _ (refZ4_side_even n) m ν t hν ht).2.1
    (refZ4Reduce _ u) (refZ4Reduce _ z)
  rwa [hn] at hh

/-- The absolutely convergent lattice contraction, with its first coarse site at zero. -/
@[expose] public noncomputable def latticeContraction (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ)
    (K : Site → ℝ) (z : Site) : ℝ :=
  ∑' uv : Site × Site, refJZ4 b m ν t uv.1 0 * K (uv.2 - uv.1) * refJZ4 b m ν t uv.2 z

/-- The lattice contraction has uniform exponential decay at fixed block side. -/
public theorem lattice_contraction_bound (m : ℕ) (ν t : ℝ)
    {c A r ε : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hr : c / (2 * b : ℝ) ≤ r)
    (hJ : ∀ u z, |refJZ4 b m ν t u z| ≤ A / b *
      Real.exp (-(c / b) * siteNorm (u - (b : ℤ) • z)))
    (K : Site → ℝ) (hK : Summable (fun z => Real.exp (r * siteNorm z) * |K z|))
    (hε : ∑' z, Real.exp (r * siteNorm z) * |K z| ≤ ε) (z : Site) :
    Summable (fun uv : Site × Site =>
      |refJZ4 b m ν t uv.1 0 * K (uv.2 - uv.1) * refJZ4 b m ν t uv.2 z|) ∧
    |latticeContraction b m ν t K z| ≤
      ((A / b)^2 * ∑' u : Site, Real.exp (-(c / (2 * b : ℝ)) * siteNorm u)) *
        ε * Real.exp (-(c / 2) * siteNorm z) := by
  let s := c / (2 * b : ℝ)
  let W (u : Site) := Real.exp (-s * siteNorm u)
  let L (w : Site) := Real.exp (r * siteNorm w) * |K w|
  let d := (A / b : ℝ)^2 * Real.exp (-(c / 2) * siteNorm z)
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : 2 * s = c / b := by dsimp [s]; ring
  have hs'' : s * b = c / 2 := by dsimp [s]; field_simp
  have hW : Summable W := by
    simpa only [W, sub_zero] using refZ4_exp_summable hs 0
  let e : Site × Site ≃ Site × Site :=
    { toFun := fun uv => (uv.1, uv.2 - uv.1)
      invFun := fun uw => (uw.1, uw.2 + uw.1)
      left_inv := fun uv => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun uw => Prod.ext rfl (add_sub_cancel_right _ _) }
  have hpair : Summable (fun uw : Site × Site => W uw.1 * L uw.2) :=
    hW.mul_of_nonneg hK (fun _ => (Real.exp_pos _).le) (fun _ => by dsimp [L]; positivity)
  have hbnd (uv : Site × Site) :
      |refJZ4 b m ν t uv.1 0 * K (uv.2 - uv.1) * refJZ4 b m ν t uv.2 z| ≤
        d * (W (e uv).1 * L (e uv).2) := by
    rcases uv with ⟨u, v⟩
    have H₁ := hJ u 0
    rw [smul_zero, sub_zero] at H₁
    have H₂ := hJ v z
    have ht := refZ4_siteNorm_sub_le ((b : ℤ) • z) v 0
    rw [sub_zero, sub_zero, refZ4_siteNorm_smul, refZ4_siteNorm_sub_comm ((b : ℤ) • z) v] at ht
    have hu := refZ4_siteNorm_sub_le v u 0
    rw [sub_zero, sub_zero] at hu
    have ht' : (b : ℝ) * siteNorm z ≤ siteNorm (v - (b : ℤ) • z) +
        siteNorm (v - u) + siteNorm u := by linarith only [ht, hu]
    have hn : 0 ≤ siteNorm (v - (b : ℤ) • z) := Real.sqrt_nonneg _
    have hex : Real.exp (-(c / b) * siteNorm u) * Real.exp (-(c / b) * siteNorm (v - (b : ℤ) • z)) ≤
        Real.exp (-(c / 2) * siteNorm z) * (Real.exp (-s * siteNorm u) * Real.exp (r * siteNorm (v - u))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← hs', ← hs'']
      linarith only [mul_le_mul_of_nonneg_left ht' hs.le, mul_nonneg hs.le hn,
        mul_le_mul_of_nonneg_right hr (show 0 ≤ siteNorm (v - u) from Real.sqrt_nonneg _)]
    simp only [abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right H₁ (abs_nonneg _)) H₂ (abs_nonneg _) (by positivity)).trans ?_
    change _ ≤ (A / b)^2 * Real.exp (-(c / 2) * siteNorm z) *
      (Real.exp (-s * siteNorm u) * (Real.exp (r * siteNorm (v - u)) * |K (v - u)|))
    calc
      _ = ((A / b)^2 * |K (v - u)|) * (Real.exp (-(c / b) * siteNorm u) *
          Real.exp (-(c / b) * siteNorm (v - (b : ℤ) • z))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hex (by positivity)).trans_eq (by ring)
  have hsD := (e.summable_iff.mpr hpair).mul_left d
  have hsum := hsD.of_nonneg_of_le (fun _ => abs_nonneg _) hbnd
  unfold latticeContraction
  have hn := norm_tsum_le_tsum_norm (f := fun uv : Site × Site =>
    refJZ4 b m ν t uv.1 0 * K (uv.2 - uv.1) * refJZ4 b m ν t uv.2 z)
    (by simpa only [Real.norm_eq_abs] using hsum)
  simp only [Real.norm_eq_abs] at hn
  refine ⟨hsum, hn.trans ?_⟩
  refine (hsum.tsum_le_tsum hbnd hsD).trans ?_
  rw [tsum_mul_left, e.tsum_eq (fun uw : Site × Site => W uw.1 * L uw.2), ← hW.tsum_mul_tsum hK hpair]
  have hW₀ : 0 ≤ ∑' u, W u := tsum_nonneg fun _ => (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε hW₀)
    (show 0 ≤ d by dsimp [d]; positivity)).trans_eq (by dsimp only [W, d, s]; ring)

omit [NeZero b] in
private theorem link_shift (m : ℕ) (ν t : ℝ) (u z w : Site) :
    refJZ4 b m ν t (u - (b : ℤ) • w) z = refJZ4 b m ν t u (z + w) := by
  unfold refJZ4
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Eventually.of_forall
  intro q
  refine sum_congr rfl fun k _ => ?_
  congr 2
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add]; ring

omit [NeZero b] [NeZero M] in
private theorem matrix_product_flip
    (J : Matrix (TorusSite (b * M)) (TorusSite M) ℝ)
    (F : Matrix (TorusSite (b * M)) (TorusSite (b * M)) ℝ) (y : TorusSite M)
    [NeZero (b * M)] :
    (Jᵀ * F * J) 0 y = ∑ u, ∑ v, J u y * F v u * J v 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Periodizing the lattice contraction yields the actual matrix product
on every even coarse torus, including the original one. -/
public theorem lattice_periodize (hv : ReferenceZ4.limit.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hM : Even M) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hJ : ∀ z, Summable (fun u => refJZ4 b m ν t u z))
    (hK : Summable (fun z => |liftKernel F z|)) (y : TorusSite M) :
    HasSum (fun w : Site => latticeContraction b m ν t (liftKernel F)
        (torusLift y + (M : ℤ) • w))
      (((refJ b m M ν t)ᵀ * liftPeriod (b * M) F * refJ b m M ν t) 0 y) := by
  let J := refJ b m M ν t
  let K := liftKernel F
  have hP := ((hv b hb ho m ν hν).2.1 M hM t ht).2.2.2.1
  have hA (v : Site) : Summable (fun u => |K (u - v)|) ∧
      ∑' u, |K (u - v)| ≤ ∑' x, |K x| := by
    exact ⟨(Equiv.subRight v).summable_iff.mpr hK, ((Equiv.subRight v).tsum_eq (fun x => |K x|)).le⟩
  have hz : torusLift (0 : TorusSite M) = 0 := by
    funext i
    exact ZMod.valMinAbs_zero M
  have h := coef_short_sandwich_periodize
    (N := b * M) (refJZ4 b m ν t · (torusLift y)) (refJZ4 b m ν t · 0) (fun u v => K (u - v))
    (J · y) (J · 0) ((liftPeriod (b * M) F)ᵀ) (hJ (torusLift y)) (hJ 0)
    (fun u => hP u y) (fun u => by rw [← hz]; exact hP u 0)
    (fun u v => by
      refine ((Equiv.neg Site).hasSum_iff.mpr (lift_periodize (M := b * M) F v u)).congr_fun fun w => ?_
      change K (u + ((b * M : ℕ) : ℤ) • w - v) =
        K (u - (v + ((b * M : ℕ) : ℤ) • (-w)))
      rw [smul_neg]
      congr 1
      abel) hA
  rw [matrix_product_flip]
  refine h.congr_fun fun w => ?_
  unfold latticeContraction
  rw [← (Equiv.prodComm Site Site).tsum_eq (fun uv : Site × Site =>
    refJZ4 b m ν t uv.1 0 * K (uv.2 - uv.1) *
      refJZ4 b m ν t uv.2 (torusLift y + (M : ℤ) • w))]
  refine tsum_congr fun uv => ?_
  rcases uv with ⟨u, v⟩
  change refJZ4 b m ν t v 0 * K (u - v) *
    refJZ4 b m ν t u (torusLift y + (M : ℤ) • w) =
    refJZ4 b m ν t (u - ((b * M : ℕ) : ℤ) • w) (torusLift y) * K (u - v) *
      refJZ4 b m ν t v 0
  rw [← link_shift, smul_smul, ← Nat.cast_mul]
  ring

end Phi44.Proofs.JContract2
