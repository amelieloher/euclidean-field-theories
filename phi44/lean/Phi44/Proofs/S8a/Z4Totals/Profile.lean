module

public import Phi44.Statements.S8a.ReferenceZ4
import Phi44.Proofs.S8a.Z4Totals.Mesh
import Phi44.Proofs.S7.RefZ4Limit.ProfileBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The quartic total from the conditional mean

Absolute convergence permits summing over the three free endpoints first.
The mass derivative contraction and its known total give the column sum
needed in paper line 1748.
-/

namespace Phi44.Proofs.Z4Totals

private theorem product_rows {ι : Type*} {f : ι → ℝ} (hf : Summable fun i => |f i|) (n : ℕ) :
    Summable (fun y : Fin n → ι => |∏ i, f (y i)|) ∧
    ∑' y : Fin n → ι, ∏ i, f (y i) = (∑' i, f i) ^ n := by
  induction n with
  | zero =>
    classical
    let : Unique (Fin 0 → ι) := ⟨⟨Fin.elim0⟩, fun y => funext fun i => Fin.elim0 i⟩
    let : Fintype (Fin 0 → ι) := Fintype.ofFinite _
    constructor
    · exact (hasSum_fintype _).summable
    · simp [tsum_fintype]
  | succ n ih =>
    let e : (ι × (Fin n → ι)) ≃ (Fin (n + 1) → ι) :=
      Fin.consEquiv (fun _ => ι)
    have he (p : ι × (Fin n → ι)) : (∏ i, f (e p i)) = f p.1 * ∏ i, f (p.2 i) := by
      simp [e, Fin.prod_univ_succ]
    constructor
    · apply e.summable_iff.mp
      exact (hf.mul_of_nonneg ih.1 (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr
        fun p => by simp only [Function.comp_apply, he, abs_mul]
    · rw [← e.tsum_eq]
      simp_rw [he]
      rw [← tsum_mul_tsum_of_summable_norm (f := f) (g := fun y : Fin n → ι => ∏ i, f (y i))
        (by simpa only [Real.norm_eq_abs] using hf)
        (by simpa only [Real.norm_eq_abs] using ih.1), ih.2]
      ring

public theorem profile_total {J : Site → Site → ℝ} {K : Site → ℝ} {s : ℕ} [NeZero s]
    {A a d : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hd : d ≠ 0)
    (hJ : ∀ x y, |J x y| ≤ A * Real.exp (-a * (siteNorm (x - (s : ℤ) • y) / (s : ℝ))))
    (hrow : ∀ x, HasSum (J x) ((s : ℝ)⁻¹ * d))
    (hK : HasSum K (d ^ 2))
    (hcon : ∀ y, K y = ((s : ℝ) ^ 2)⁻¹ * ∑' x, J x 0 * J x y) :
    (∀ ys : Fin 4 → Site, Summable fun x => ∏ i, J x (ys i)) ∧
    HasSum (fun ys : Fin 3 → Site => ∑' x, ∏ i, J x (Fin.cons (α := fun _ => Site) 0 ys i)) (d ^ 4) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have he (x y : Site) : |J x y| ≤ A * Real.exp (-(a / (s : ℝ)) * siteNorm (x - (s : ℤ) • y)) := by
    convert hJ x y using 3; ring
  refine ⟨fun ys => refZ4_profile_summable hA (div_pos ha hs) he ys, ?_⟩
  obtain ⟨B, hB, hmesh⟩ := mesh_exp_sum ha
  have hr (x : Site) : Summable (fun y => |J x y|) ∧ ∑' y, |J x y| ≤ A * B := by
    have h := (hmesh s x).1.mul_left A
    have h' := h.of_nonneg_of_le (fun _ => abs_nonneg _) (hJ x)
    exact ⟨h', (h'.tsum_le_tsum (hJ x) h).trans (by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hmesh s x).2 hA)⟩
  have hcol : Summable fun x => |J x 0| :=
    ((refZ4_exp_summable (div_pos ha hs) ((s : ℤ) • (0 : Site))).mul_left A)
      |>.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => he x 0)
  have hprod (n : ℕ) : Summable (fun p : Site × (Fin n → Site) => |J p.1 0 * ∏ i, J p.1 (p.2 i)|) := by
    apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2
    refine ⟨fun x => ?_, ?_⟩
    · simpa only [abs_mul] using ((product_rows (hr x).1 n).1.mul_left |J x 0|)
    · refine (hcol.mul_right ((A * B) ^ n)).of_nonneg_of_le (fun x => tsum_nonneg fun _ => abs_nonneg _) fun x => ?_
      simp only [abs_mul, tsum_mul_left, Finset.abs_prod]
      have hp := (product_rows (f := fun y => |J x y|) (by simp only [abs_abs]; exact (hr x).1) n).2
      rw [hp]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg fun _ => abs_nonneg _) (hr x).2 n)
        (abs_nonneg _)
  let R := (s : ℝ)⁻¹ * d
  let L := ∑' x : Site, J x 0
  have hpair : Summable (fun p : Site × Site => J p.1 0 * J p.1 p.2) := by
    apply Summable.of_norm
    let e (p : Site × Site) : Site × (Fin 1 → Site) := (p.1, fun _ => p.2)
    have he : Function.Injective e := fun p q h =>
      Prod.ext (congrArg (fun r : Site × (Fin 1 → Site) => r.1) h)
        (congrArg (fun r : Site × (Fin 1 → Site) => r.2 0) h)
    simpa only [Real.norm_eq_abs, Function.comp_def, Fin.prod_univ_one, e] using
      (hprod 1).comp_injective he
  have hL : L = (s : ℝ) ^ 3 * d := by
    have h := hK.tsum_eq
    simp_rw [hcon, tsum_mul_left] at h
    have hw := hpair.prod_symm.tsum_prod
    change (∑' (p : Site × Site), J p.2 0 * J p.2 p.1) = (∑' y : Site, ∑' x : Site, J x 0 * J x y) at hw
    have hc := (Equiv.prodComm Site Site).tsum_eq (fun p : Site × Site => J p.1 0 * J p.1 p.2)
    change (∑' p : Site × Site, J p.2 0 * J p.2 p.1) =
      (∑' p : Site × Site, J p.1 0 * J p.1 p.2) at hc
    rw [← hw, hc, hpair.tsum_prod] at h
    change ((s : ℝ) ^ 2)⁻¹ * (∑' x : Site, ∑' y : Site, J x 0 * J x y) = _ at h
    simp_rw [tsum_mul_left, fun x => (hrow x).tsum_eq] at h
    rw [tsum_mul_right] at h
    change ((s : ℝ) ^ 2)⁻¹ * (L * R) = _ at h
    dsimp [R] at h
    field_simp [hs.ne'] at h
    exact h
  let F (p : Site × (Fin 3 → Site)) := J p.1 0 * ∏ i, J p.1 (p.2 i)
  have hF : Summable F := (by simpa only [Real.norm_eq_abs] using hprod 3 : Summable fun p => ‖F p‖).of_norm
  have ht : (∑' p, F p) = d ^ 4 := by
    rw [hF.tsum_prod]
    simp only [F, tsum_mul_left, fun x => (product_rows (hr x).1 3).2,
      fun x => (hrow x).tsum_eq]
    rw [tsum_mul_right]
    change L * R ^ 3 = _
    rw [hL]
    dsimp [R]
    field_simp [hs.ne']
  have hsum : Summable (fun y : Fin 3 → Site => ∑' x, F (x, y)) :=
    hF.prod_symm.prod
  have he : (∑' y : Fin 3 → Site, ∑' x : Site, F (x, y)) = d ^ 4 :=
    hF.prod_symm.tsum_prod.symm.trans ((Equiv.prodComm _ _).tsum_eq F |>.trans ht)
  exact (he ▸ hsum.hasSum).congr_fun fun y => by simp [F, Fin.prod_univ_succ]

end Phi44.Proofs.Z4Totals
