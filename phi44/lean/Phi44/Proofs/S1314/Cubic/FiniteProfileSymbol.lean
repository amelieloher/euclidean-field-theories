module

public import Phi44.Proofs.S1314.Cubic.SourceFourier
public import Phi44.Proofs.S7.Ref.ProfileReal
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.RefPlaneWave

/-!
# The cubic multiplier at a fixed block side

The fine-torus average reduces to an average of the periodic
profile over one block. The size of that block stays fixed
when the depth of the torus increases at fixed level.
-/

open Matrix Finset Complex
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

@[expose] public noncomputable def cubicProfileMultiplier (s : ℕ) [NeZero s] (τ ν t : ℝ)
    (p q r : Fin 4 → ℂ) : ℂ :=
  ((1 + τ * t : ℝ) : ℂ)⁻¹ * ((s : ℂ) ^ 4)⁻¹ *
    ∑ d : TorusSite s, conj (periodicRefProfile s τ ν t p (liftSite d) none) *
      conj (periodicRefProfile s τ ν t q (liftSite d) none) *
      conj (periodicRefProfile s τ ν t r (liftSite d) none)

private theorem fine_val_finEquiv (n : ℕ) [NeZero n] (a : Fin n) :
    (ZMod.finEquiv n a).val = a.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => rfl

private def fineBlockEquiv (s N : ℕ) [NeZero s] [NeZero N] :
    TorusSite N × TorusSite s ≃ TorusSite (s * N) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans <|
    Equiv.piCongrRight fun _ =>
      ((Equiv.prodCongr (ZMod.finEquiv N).symm (ZMod.finEquiv s).symm).trans finProdFinEquiv).trans <|
        (finCongr (Nat.mul_comm N s)).trans (ZMod.finEquiv (s * N)).toEquiv

private theorem fineBlockEquiv_val {N s : ℕ} [NeZero s] [NeZero N] (u : TorusSite N) (d : TorusSite s)
    (i : Fin 4) : ((fineBlockEquiv s N (u, d) i).val : ℤ) = (s : ℤ) * ((u i).val : ℤ) + (liftSite d i) := by
  change ((ZMod.finEquiv (s * N) ((finCongr (Nat.mul_comm N s))
    (finProdFinEquiv ((ZMod.finEquiv N).symm (u i), (ZMod.finEquiv s).symm (d i))))).val : ℤ) = _
  rw [fine_val_finEquiv]
  change ((finProdFinEquiv ((ZMod.finEquiv N).symm (u i), (ZMod.finEquiv s).symm (d i))).val : ℤ) = _
  rw [finProdFinEquiv_apply_val, ← fine_val_finEquiv N ((ZMod.finEquiv N).symm (u i)),
    ← fine_val_finEquiv s ((ZMod.finEquiv s).symm (d i)), RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  push_cast
  change _ = _ + ((d i).val : ℤ)
  ring

private theorem cubic_periodic_profile_row {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b)
    (hN : Even N) (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (ha : GaussianReference.alias.Stmt) (x : TorusSite (b ^ m * N)) (u q : TorusSite N) (d : Site)
    (hx : ∀ i, ((x i).val : ℤ) = ((b ^ m : ℕ) : ℤ) * ((u i).val : ℤ) + d i) :
    cubicProfileRow (s := b ^ m) (condMean b 0 m N ν t) x q =
      conj (periodicRefProfile (b ^ m) (tau b m) ν t (fun i => (torusMomentum q i : ℂ)) d none) *
        conj (formWave q u) := by
  let s := b ^ m
  have : NeZero s := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  let J := condMean b 0 m N ν t
  let P (k : TorusSite N) := periodicRefProfile s (tau b m) ν t (fun i => (torusMomentum k i : ℂ)) d none
  let U (k : TorusSite N) := P k * formWave k u
  have hC (y : TorusSite N) : (J x y : ℂ) =
      (s : ℂ)⁻¹ * (((N : ℂ) ^ 4)⁻¹ *
        ∑ k, U k * conj (formWave k y)) := by
    refine (refProfileKernel_ofReal (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave)
      ha torusFourier hb ho hN m hν ht x u y d hx).symm.trans ?_
    simp only [refProfileKernel, U, P, s, formWave, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have hPair (k : TorusSite N) : (∑ y, conj (formWave k y) * formWave q y) =
      if q = k then (N : ℂ) ^ 4 else 0 := by
    calc
      _ = ∑ y, formWave q y * conj (formWave k y) := sum_congr rfl fun y _ => mul_comm ..
      _ = _ := by
        simpa only [formWave, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg] using (torusFourier N).1 q k
  apply (star_injective (R := ℂ))
  change conj (cubicProfileRow J x q) = conj (conj (P q) * conj (formWave q u))
  simp only [cubicProfileRow, map_mul, map_sum, conj_natCast, conj_ofReal, conj_conj]
  change (s : ℂ) * (∑ y, (J x y : ℂ) * formWave q y) = U q
  have he : (∑ y, (J x y : ℂ) * formWave q y) =
      (s : ℂ)⁻¹ * (((N : ℂ) ^ 4)⁻¹ *
        ∑ k, U k * (∑ y, conj (formWave k y) * formWave q y)) := by
    simp_rw [hC, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => by ring
  rw [he]
  simp_rw [hPair]
  have hU (k : TorusSite N) : U k * (if q = k then (N : ℂ) ^ 4 else 0) =
      if k = q then U q * (N : ℂ) ^ 4 else 0 := by
    by_cases h : k = q
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hU]
  simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hs, hn]

/-- At fixed block side the multiplier samples one continuous
periodic symbol at the three angular momenta. -/
public theorem cubic_referenceMultiplier_periodic {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (ha : GaussianReference.alias.Stmt)
    (hrow : (condMean b 0 m N ν t *ᵥ fun _ => 1) =
      fun _ => ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹)
    (p q r : TorusSite N) (hzero : p + q + r = 0) :
    cubicReferenceMultiplier b m N ν t (p, q, r) =
      cubicProfileMultiplier (b ^ m) (tau b m) ν t (fun i => (torusMomentum p i : ℂ))
        (fun i => (torusMomentum q i : ℂ)) (fun i => (torusMomentum r i : ℂ)) := by
  let s := b ^ m
  have : NeZero s := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  let J := condMean b 0 m N ν t
  let E := fineBlockEquiv s N
  let P (k : TorusSite N) (d : TorusSite s) :=
    conj (periodicRefProfile s (tau b m) ν t (fun i => (torusMomentum k i : ℂ)) (liftSite d) none)
  let Y (x : TorusSite (s * N)) := cubicProfileRow J x p * cubicProfileRow J x q * cubicProfileRow J x r
  have hY (a : TorusSite N × TorusSite s) : Y (E a) = P p a.2 * P q a.2 * P r a.2 := by
    have H (k : TorusSite N) : cubicProfileRow J (E a) k = P k a.2 * conj (formWave k a.1) :=
      cubic_periodic_profile_row hb ho hN m hν ht ha (E a) a.1 k (liftSite a.2)
        (fineBlockEquiv_val a.1 a.2)
    have hW (j k : TorusSite N) : formWave (j + k) a.1 = formWave j a.1 * formWave k a.1 := by
      simp only [formWave_char, Pi.add_apply, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
    have hW' : (conj (formWave p a.1) * conj (formWave q a.1)) * conj (formWave r a.1) = 1 := by
      rw [← map_mul, ← map_mul, ← hW, ← hW, hzero]
      simp [formWave_char]
    unfold Y
    rw [H, H, H, show (P p a.2 * conj (formWave p a.1)) * (P q a.2 * conj (formWave q a.1)) *
        (P r a.2 * conj (formWave r a.1)) =
        (P p a.2 * P q a.2 * P r a.2) *
          ((conj (formWave p a.1) * conj (formWave q a.1)) * conj (formWave r a.1)) by ring,
      hW', mul_one]
  rw [cubic_referenceMultiplier_average m hrow]
  change _ * _ * (∑ x, Y x) = _
  rw [← E.sum_comp Y]
  simp_rw [hY]
  rw [Fintype.sum_prod_type]
  change _ * _ * (∑ _ : TorusSite N, ∑ d : TorusSite s, P p d * P q d * P r d) = _
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (TorusSite N) : ℂ) = (N : ℂ) ^ 4 := by simp [TorusSite]
  rw [Finset.card_univ, hcard]
  change ((1 + tau b m * t : ℝ) : ℂ)⁻¹ * ((s : ℂ) * (N : ℂ))⁻¹ ^ 4 *
    ((N : ℂ) ^ 4 * ∑ d, P p d * P q d * P r d) = _
  unfold cubicProfileMultiplier
  change _ = ((1 + tau b m * t : ℝ) : ℂ)⁻¹ * ((s : ℂ) ^ 4)⁻¹ * ∑ d, P p d * P q d * P r d
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hs, hn]

end Phi44.Proofs
