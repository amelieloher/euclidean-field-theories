module

public import Phi44.Defs.S7.Reference
import Phi44.Proofs.S7.Levels.FormFactor
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Centered alias indices

The centered cube of paper line 654 makes the lattice and continuum momenta
comparable on consecutive meshes. Reindexing preserves the lattice symbol
and changes a momentum only by an integral multiple of its period.
-/

public section

namespace Phi44.Proofs

/-- Alias indices in the centered cube of width `s`. -/
@[expose] def levelsCenteredAliases (s : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Icc (-(((s : ℤ) - 1) / 2)) ((s : ℤ) / 2)

@[expose] noncomputable def levelsCenteredMomentum {N : ℕ} (j : TorusSite N) : Fin 4 → ℝ :=
  fun i => 2 * Real.pi * (ZMod.valMinAbs (j i) : ℝ) / N

@[expose] noncomputable def levelsUnscaledAlias (q : Fin 4 → ℝ) (k : Site) : Fin 4 → ℝ :=
  fun i => q i + 2 * Real.pi * (k i : ℝ)

@[expose] noncomputable def levelsAliasAngle (s : ℕ) (q : Fin 4 → ℝ) (k : Site) : Fin 4 → ℝ :=
  fun i => levelsUnscaledAlias q k i / s

@[expose] noncomputable def levelsAliasShape (s : ℕ) (q : Fin 4 → ℝ) (k : Site) : ℝ :=
  ∏ i, aliasFactor s (levelsAliasAngle s q k i)

@[expose] noncomputable def levelsAliasDenom (s : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k : Site) : ℝ :=
  ν * ((s : ℝ) ^ 2 * omegaSymbol (levelsAliasAngle s q k) /
    (1 - omegaSymbol (levelsAliasAngle s q k) / 64)) + t

theorem levels_centeredAlias_bound {s : ℕ} (hs : Odd s) {k : Site}
    (hk : k ∈ levelsCenteredAliases s) (i : Fin 4) :
    |(k i : ℝ)| ≤ ((s : ℝ) - 1) / 2 := by
  have he : (((s : ℤ) / 2 : ℤ) : ℝ) = ((s : ℝ) - 1) / 2 := by
    have h : (s : ℤ) / 2 * 2 = (s : ℤ) - 1 := by obtain ⟨n, hn⟩ := hs; omega
    exact (eq_div_iff (by norm_num)).mpr (by exact_mod_cast h)
  simp only [levelsCenteredAliases, Fintype.mem_piFinset, Finset.mem_Icc] at hk
  rw [← he, abs_le]
  have hlo : -((s : ℤ) / 2) ≤ k i := by
    have hh := (hk i).1
    omega
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast (hk i).2⟩

theorem levels_centeredAlias_angle {s : ℕ} (hs : Odd s) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) {k : Site} (hk : k ∈ levelsCenteredAliases s) (i : Fin 4) :
    |levelsAliasAngle s q k i| ≤ Real.pi := by
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs.pos
  rw [levelsAliasAngle, abs_div, abs_of_pos hs₀]
  apply (div_le_iff₀ hs₀).mpr
  calc
    _ ≤ |q i| + |2 * Real.pi * (k i : ℝ)| := abs_add_le ..
    _ ≤ Real.pi + 2 * Real.pi * (((s : ℝ) - 1) / 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      exact add_le_add (hq i)
        (mul_le_mul_of_nonneg_left (levels_centeredAlias_bound hs hk i) (by positivity))
    _ = _ := by ring

theorem levels_centeredMomentum_bound {N : ℕ} [NeZero N] (j : TorusSite N) (i : Fin 4) :
    |levelsCenteredMomentum j i| ≤ Real.pi := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h := (j i).valMinAbs_mem_Ioc
  have h' : |(ZMod.valMinAbs (j i) : ℝ)| * 2 ≤ N := by
    rw [show (2 : ℝ) = |(2 : ℝ)| by norm_num, ← abs_mul, abs_le]
    exact ⟨by exact_mod_cast h.1.le, by exact_mod_cast h.2⟩
  rw [levelsCenteredMomentum, abs_div, abs_of_pos hN, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply (div_le_iff₀ hN).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]

private def coarseWrap {N : ℕ} (j : ZMod N) : ℤ :=
  if j.val ≤ N / 2 then 0 else 1

private theorem coarseWrap_spec {N : ℕ} [NeZero N] (j : ZMod N) :
    (j.val : ℤ) = j.valMinAbs + (N : ℤ) * coarseWrap j := by
  rw [ZMod.valMinAbs_def_pos, coarseWrap]
  split <;> simp

private def levelsAliasIndexCoord (s : ℕ) [NeZero s] {N : ℕ} (j : ZMod N) :
    Fin s ≃ {k : ℤ // k ∈ Finset.Icc (-(((s : ℤ) - 1) / 2)) ((s : ℤ) / 2)} where
  toFun k := ⟨((k.val : ZMod s) + (coarseWrap j : ZMod s)).valMinAbs, by
    rw [Finset.mem_Icc]
    have h := ((k.val : ZMod s) + (coarseWrap j : ZMod s)).valMinAbs_mem_Ioc
    rw [Set.mem_Ioc] at h
    omega⟩
  invFun k := ⟨((k.val - coarseWrap j : ℤ) : ZMod s).val, ZMod.val_lt _⟩
  left_inv k := by
    apply Fin.ext
    dsimp
    rw [Int.cast_sub, ZMod.coe_valMinAbs, add_sub_cancel_right,
      ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    classical
    apply Subtype.ext
    dsimp
    rw [ZMod.natCast_zmod_val, Int.cast_sub, sub_add_cancel]
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp k.property
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl, ?_⟩
    rw [Set.mem_Ioc]
    omega

/-- The bijection used to reindex the sum in paper line 601. -/
def levelsAliasIndex (s : ℕ) [NeZero s] {N : ℕ} (j : TorusSite N) :
    (Fin 4 → Fin s) ≃ {k : Site // k ∈ levelsCenteredAliases s} where
  toFun k := ⟨fun i => (levelsAliasIndexCoord s (j i) (k i)).val,
    Fintype.mem_piFinset.mpr fun i => (levelsAliasIndexCoord s (j i) (k i)).property⟩
  invFun k i := (levelsAliasIndexCoord s (j i)).symm ⟨k.val i, Fintype.mem_piFinset.mp k.property i⟩
  left_inv k := funext fun i => (levelsAliasIndexCoord s (j i)).symm_apply_apply (k i)
  right_inv k := Subtype.ext (funext fun i =>
    congrArg Subtype.val ((levelsAliasIndexCoord s (j i)).apply_symm_apply
      ⟨k.val i, Fintype.mem_piFinset.mp k.property i⟩))

theorem levels_aliasMomentum_wrap {s N : ℕ} [NeZero s] [NeZero N] (j : TorusSite N)
    (k : Fin 4 → Fin s) (i : Fin 4) :
    ∃ z : ℤ, aliasMomentum s (torusMomentum j) k i =
      levelsAliasAngle s (levelsCenteredMomentum j) (levelsAliasIndex s j k) i + z * (2 * Real.pi) := by
  let l := (levelsAliasIndex s j k).val i
  have hl : (l : ZMod s) = (k i).val + (coarseWrap (j i) : ZMod s) := by
    unfold l levelsAliasIndex levelsAliasIndexCoord
    exact ZMod.coe_valMinAbs _
  have hdiv : (s : ℤ) ∣ (k i).val + coarseWrap (j i) - l := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ s).mp
    simpa only [Int.cast_add, Int.cast_natCast] using hl
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨z, ?_⟩
  have hcast : ((k i).val : ℝ) + (coarseWrap (j i) : ℝ) - l = (s : ℝ) * z := by exact_mod_cast hz
  have hj : ((j i).val : ℝ) = (ZMod.valMinAbs (j i) : ℝ) + (N : ℝ) * (coarseWrap (j i) : ℝ) := by
    exact_mod_cast coarseWrap_spec (j i)
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold aliasMomentum levelsAliasAngle levelsUnscaledAlias torusMomentum levelsCenteredMomentum
  change _ = (_ + 2 * Real.pi * l) / s + _
  rw [hj]
  field_simp [hs, hN]
  linear_combination (N : ℝ) * hcast

theorem levels_aliasShape_reindex {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s)
    (j : TorusSite N) (k : Fin 4 → Fin s) :
    aliasF s (torusMomentum j) k =
      levelsAliasShape s (levelsCenteredMomentum j) (levelsAliasIndex s j k) := by
  unfold aliasF levelsAliasShape
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨z, hz⟩ := levels_aliasMomentum_wrap j k i
  rw [hz]
  exact (levels_aliasFactor_periodic hs).int_mul z _

theorem levels_aliasDenom_reindex {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) (ν t : ℝ) :
    aliasA s ν t (torusMomentum j) k =
      levelsAliasDenom s ν t (levelsCenteredMomentum j) (levelsAliasIndex s j k) := by
  have hω : omegaSymbol (aliasMomentum s (torusMomentum j) k) =
      omegaSymbol (levelsAliasAngle s (levelsCenteredMomentum j) (levelsAliasIndex s j k)) := by
    unfold omegaSymbol
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨z, hz⟩ := levels_aliasMomentum_wrap j k i
    rw [hz, Real.cos_add_int_mul_two_pi]
  rw [aliasA, levelsAliasDenom, hω]
  ring

end Phi44.Proofs
