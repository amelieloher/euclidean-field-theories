module

public import Phi44.Proofs.S7.Ref.ProfileChain
public import Phi44.Proofs.S7.Ref.ProfileDistance
import Phi44.Proofs.S7.Ref.Periodization

/-!
# Translating profile blocks

A one-step translation of a block center lifts to a translation by
the block width. The fine distance along that translation stays within
one block width of its initial distance.
-/

namespace Phi44.Proofs

private theorem scaleSite_val {s N : ℕ} [NeZero s] [NeZero N] (y : TorusSite N) (k : Fin 4) :
    (scaleSite s y k).val = (y k).val * s := by
  rw [scaleSite, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [Nat.mul_comm s N]
  exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (y k)) (NeZero.pos s)

private theorem cdist_add_pos {N : ℕ} (a b c : ZMod N) : cdist (a + c) (b + c) = cdist a b := by
  simp only [cdist, add_sub_add_right_eq_sub]

private theorem scaleSite_add {s N : ℕ} [NeZero s] [NeZero N] (u v : TorusSite N) :
    scaleSite s (u + v) = scaleSite s u + scaleSite s v := by
  funext k
  have hh : ((u k + v k).val : ZMod N) = (((u k).val + (v k).val : ℕ) : ZMod N) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ((u k + v k).val : ℤ) (((u k).val + (v k).val : ℕ) : ℤ) N).mp (by simpa only [Int.cast_natCast] using hh)
  have he : (((u k).val + (v k).val : ℕ) : ℤ) = ((u k + v k).val : ℤ) + (N : ℤ) * l := by
    linarith only [hl]
  have hc := congrArg (fun z : ℤ => ((z * (s : ℤ) : ℤ) : ZMod (s * N))) he
  simp only [add_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hc
  have hz : (N : ZMod (s * N)) * (l : ZMod (s * N)) * (s : ZMod (s * N)) = 0 := by
    rw [show (N : ZMod (s * N)) * (l : ZMod (s * N)) * (s : ZMod (s * N)) =
      (((s * N : ℕ) : ZMod (s * N))) * (l : ZMod (s * N)) by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  rw [hz, add_zero] at hc
  simp only [scaleSite, Pi.add_apply, Nat.cast_mul]
  simpa only [Nat.cast_add, add_mul, Pi.add_apply] using hc.symm

private theorem scaleSite_unit {s N : ℕ} [NeZero s] [NeZero N] (hN : 1 < N) (k : Fin 4) :
    scaleSite s (unitSite k : TorusSite N) = s • (unitSite k : TorusSite (s * N)) := by
  funext j
  by_cases h : j = k
  · subst j
    simp only [unitSite, scaleSite, Pi.single_eq_same, Pi.smul_apply, ZMod.val_one'' hN.ne', one_mul,
      nsmul_eq_mul, mul_one]
  · simp only [unitSite, scaleSite, Pi.single_eq_of_ne h, Pi.smul_apply, ZMod.val_zero, zero_mul,
      Nat.cast_zero, smul_zero]

/-- Translating the coarse center by a unit vector translates the entire
block by the block width in the same direction. -/
public theorem blockAvg_translate_unit {s N : ℕ} [NeZero s] [NeZero N] (hN : 1 < N)
    (x : TorusSite N) (w : TorusSite (s * N)) (k : Fin 4) :
    blockAvg s N (x + unitSite k) (w + s • unitSite k) = blockAvg s N x w := by
  have he : inBlock s (x + unitSite k) (w + s • unitSite k) ↔ inBlock s x w := by
    simp only [inBlock, torusDistInf, scaleSite_add, scaleSite_unit hN, Pi.add_apply, cdist_add_pos]
  simp only [blockAvg, Matrix.of_apply, he]

/-- Moving through a coordinate by `n` steps costs at most `n` in
graph distance. -/
public theorem torusDist1_unit_nsmul_le {N : ℕ} [NeZero N] (w : TorusSite N) (n : ℕ) (k : Fin 4) :
    (torusDist1 (w + n • unitSite k) w : ℝ) ≤ n := by
  have h (j : Fin 4) : (cdist ((w + n • (unitSite k : TorusSite N)) j) (w j) : ℝ) ≤ if j = k then (n : ℝ) else 0 := by
    by_cases hj : j = k
    · subst j
      simp only [ite_true, Pi.add_apply, unitSite, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
        Pi.single_eq_same, mul_one]
      have hh := cdist_intCast_le (x := w k + (n : ZMod N)) (y := w k) (n : ℤ) (by push_cast; ring)
      simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hh
    · simp [hj, unitSite, cdist]
  rw [torusDist1, Nat.cast_sum]
  exact (Finset.sum_le_sum fun j _ => h j).trans_eq (by simp)

private theorem siteEquiv_preserves_dist1 {P Q : ℕ} (h : P = Q) (x y : TorusSite P) :
    torusDist1 (profileSiteEquiv h x) (profileSiteEquiv h y) = torusDist1 x y := by
  subst Q
  rfl

/-- Site transport preserves graph distance. -/
public theorem profileFineSite_dist1 {b i m N : ℕ} (hi : i ≤ m)
    (x y : TorusSite (b ^ i * (b ^ (m - i) * N))) :
    torusDist1 (profileFineSiteEquiv hi x) (profileFineSiteEquiv hi y) = torusDist1 x y :=
  siteEquiv_preserves_dist1 _ x y

private theorem siteEquiv_preserves_add_unit {P Q : ℕ} (h : P = Q) (x : TorusSite P)
    (n : ℕ) (k : Fin 4) :
    profileSiteEquiv h (x + n • unitSite k) = profileSiteEquiv h x + n • unitSite k := by
  subst Q
  rfl

/-- Fine translations commute with the site transport. -/
public theorem profileFineSite_add_unit {b i m N : ℕ} (hi : i ≤ m)
    (x : TorusSite (b ^ i * (b ^ (m - i) * N))) (n : ℕ) (k : Fin 4) :
    profileFineSiteEquiv hi (x + n • unitSite k) = profileFineSiteEquiv hi x + n • unitSite k :=
  siteEquiv_preserves_add_unit _ x n k

private theorem scaleSite_nested {a s N P : ℕ} [NeZero s] [NeZero N] (h : a * (s * N) = P)
    (y : TorusSite N) (h' : a * s * N = P) :
    profileSiteEquiv h (scaleSite a (scaleSite s y)) = profileSiteEquiv h' (scaleSite (a * s) y) := by
  subst P
  have hev' {L M : ℕ} (he : L = M) (z : Fin 4 → ℕ) (j : Fin 4) :
      profileSiteEquiv he (fun k => (z k : ZMod L)) j = (z j : ZMod M) := by subst M; rfl
  have hsc : scaleSite a (scaleSite s y) = fun j =>
      ((((y j).val * s) * a : ℕ) : ZMod (a * (s * N))) := by
    funext j
    rw [scaleSite, scaleSite_val]
  rw [hsc]
  change _ = profileSiteEquiv h' (fun j => (((y j).val * (a * s) : ℕ) : ZMod (a * s * N)))
  funext j
  rw [hev', hev']
  congr 1
  ac_rfl

/-- After site transport, successive scaled centers are the combined
center of the fine reference chain. -/
public theorem profileFineSite_scale {b i m N : ℕ} [NeZero b] [NeZero N] (hi : i ≤ m) (y : TorusSite N) :
    profileFineSiteEquiv hi (scaleSite (b ^ i) (scaleSite (b ^ (m - i)) y)) =
      scaleSite (b ^ m) y := by
  have hp : b ^ i * b ^ (m - i) = b ^ m := by rw [← pow_add, Nat.add_sub_of_le hi]
  unfold profileFineSiteEquiv
  rw [scaleSite_nested _ _ (by rw [hp])]
  generalize b ^ i * b ^ (m - i) = a at hp ⊢
  subst a
  rfl

end Phi44.Proofs
