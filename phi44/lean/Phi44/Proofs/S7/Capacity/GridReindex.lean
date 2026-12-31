module

public import Phi44.Proofs.S7.Capacity.SymbolAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relabeling for the real Fourier grid

The wave equations use unsigned labels. Translating the coarse momentum
to a centered chart permutes the aliases and identifies which label
can have a vanishing eigenvalue.
-/

open Complex Finset
open scoped BigOperators

namespace Phi44.Proofs

/-- Nonnegative lift of a label of the fine alias. -/
@[expose] public def capacityUnsignedAlias {b : ℕ} (k : Fin 4 → Fin b) : Site :=
  fun j => ((k j : ℕ) : ℤ)

private def capacityUnsignedEquiv (b : ℕ) [NeZero b] :
    (Fin 4 → Fin b) ≃ TorusSite b :=
  Equiv.piCongrRight fun _ => (ZMod.finEquiv b).toEquiv

private theorem capacity_unsigned_cast {b : ℕ} [NeZero b] (k : Fin 4 → Fin b) (j : Fin 4) :
    (capacityUnsignedAlias k j : ZMod b) = capacityUnsignedEquiv b k j := by
  change (((k j : ℕ) : ℤ) : ZMod b) = ZMod.finEquiv b (k j)
  rw [Int.cast_natCast]
  apply ZMod.val_injective b
  rw [ZMod.val_natCast_of_lt (k j).isLt]
  cases b with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ b => rfl

private theorem capacity_momentum_same_residue {b : ℕ} [NeZero b] (q : Fin 4 → ℂ)
    {k l : Site} (h : ∀ j, (k j : ZMod b) = (l j : ZMod b)) :
    ∃ n : Site, complexAliasMomentum b q l = capacityMomentumShift (complexAliasMomentum b q k) n := by
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he (j : Fin 4) : ∃ n : ℤ, l j = k j + (b : ℤ) * n := by
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ b).mp (h j)
    exact ⟨n, by linarith only [hn]⟩
  choose n hn using he
  refine ⟨n, ?_⟩
  funext j
  simp only [complexAliasMomentum, capacityMomentumShift, hn]
  push_cast
  field_simp
  ring

private theorem capacity_poly_periodic {N : ℕ} [NeZero N]
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (p : Fin 4 → ℂ) (n : Site) :
    capacityPerturbationSymbol F (capacityMomentumShift p n) = capacityPerturbationSymbol F p := by
  have h (z : TorusSite N) (q : Fin 4 → ℂ) :
      capacityShortWave q z = capacityFineWave (fun j => (z j).valMinAbs) q := by
    unfold capacityShortWave capacityFineWave
    rw [mul_comm]
  simp only [capacityPerturbationSymbol, h, capacityFineWave_translate]

/-- On the unsigned labels the symbol has the same polynomial quotient. -/
public theorem capacityExtensionSymbol_eq_unsigned {b s N : ℕ} [NeZero b] [NeZero s] [NeZero N]
    (τ ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ) (g : (Fin 4 → ℂ) → ℂ)
    (hg : ∀ p n, g (capacityMomentumShift p n) = g p) (q : Fin 4 → ℂ) :
    capacityExtensionSymbol b s τ ν t F g q =
      capacityAliasQuotient
        (fun k : Fin 4 → Fin b => capacityScaledAlias b s τ ν t F q (capacityUnsignedAlias k))
        (fun k => complexAliasWeight b q (capacityUnsignedAlias k))
        (fun k => g (complexAliasMomentum b q (capacityUnsignedAlias k))) := by
  let e := capacityUnsignedEquiv b
  have hc (k : Fin 4 → Fin b) (j : Fin 4) :
      (capacityUnsignedAlias k j : ZMod b) = (liftSite (e k) j : ZMod b) := by
    rw [liftSite_cast_eq, capacity_unsigned_cast]
  have hp (k : Fin 4 → Fin b) := capacity_momentum_same_residue q (hc k)
  have hL (k : Fin 4 → Fin b) : capacityScaledAlias b s τ ν t F q (liftSite (e k)) =
      capacityScaledAlias b s τ ν t F q (capacityUnsignedAlias k) := by
    obtain ⟨n, hn⟩ := hp k
    rw [capacityScaledAlias, capacityScaledAlias, hn, capacity_poly_periodic]
    have he := periodicRefPrecision_translate s τ ν t (complexAliasMomentum b q (capacityUnsignedAlias k)) n
    exact congrArg (fun z => (b : ℂ) ^ 2 * (z + _)) he
  have hf (k : Fin 4 → Fin b) : complexAliasWeight b q (liftSite (e k)) =
      complexAliasWeight b q (capacityUnsignedAlias k) :=
    (complexAlias_congr q 0 0 (hc k)).2.1.symm
  have hu (k : Fin 4 → Fin b) : g (complexAliasMomentum b q (liftSite (e k))) =
      g (complexAliasMomentum b q (capacityUnsignedAlias k)) := by
    obtain ⟨n, hn⟩ := hp k
    rw [hn, hg]
  unfold capacityExtensionSymbol
  rw [← capacityAliasQuotient_equiv e,
    show (fun a => capacityScaledAlias b s τ ν t F q (liftSite a)) ∘ e = _ from funext hL,
    show (fun a => complexAliasWeight b q (liftSite a)) ∘ e = _ from funext hf,
    show (fun a => g (complexAliasMomentum b q (liftSite a))) ∘ e = _ from funext hu]

/-- A translated centered chart supplies a distinguished unsigned alias,
with nonzero eigenvalues at every other label and a nonzero denominator. -/
public theorem capacity_grid_anchor {b s N : ℕ} [NeZero b] [NeZero s] [NeZero N]
    (hb : Odd b) (τ ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (q : Fin 4 → ℂ) (n : Site)
    (hL : ∀ k ∈ (centredBlock b).erase 0,
      capacityScaledAlias b s τ ν t F (capacityMomentumShift q n) k ≠ 0)
    (hD : capacityExtensionDenominator ((centredBlock b).erase 0) 0
      (complexAliasWeight b (capacityMomentumShift q n))
      (capacityScaledAlias b s τ ν t F (capacityMomentumShift q n)) ≠ 0) :
    let L := fun k : Fin 4 → Fin b => capacityScaledAlias b s τ ν t F q (capacityUnsignedAlias k)
    let f := fun k : Fin 4 → Fin b => complexAliasWeight b q (capacityUnsignedAlias k)
    ∃ k₀, (∀ k ≠ k₀, L k ≠ 0) ∧ capacityExtensionDenominator (univ.erase k₀) k₀ f L ≠ 0 := by
  classical
  intro L f
  let z := capacityMomentumShift q n
  let a : TorusSite b := fun j => (n j : ZMod b)
  let e := ((centeredAliasEquiv b hb).trans (Equiv.addRight a)).trans (capacityUnsignedEquiv b).symm
  have hc (k : {k : Site // k ∈ centredBlock b}) (j : Fin 4) :
      ((k.val + n) j : ZMod b) = (capacityUnsignedAlias (e k) j : ZMod b) := by
    rw [capacity_unsigned_cast]
    change ((k.val + n) j : ZMod b) =
      capacityUnsignedEquiv b ((capacityUnsignedEquiv b).symm (centeredAliasEquiv b hb k + a)) j
    rw [Equiv.apply_symm_apply]
    simp only [Pi.add_apply, Int.cast_add, centeredAliasEquiv_apply, a]
  have he (k : {k : Site // k ∈ centredBlock b}) :
      complexAliasMomentum b z k.val = complexAliasMomentum b q (k.val + n) := by
    funext j
    simp only [z, complexAliasMomentum, capacityMomentumShift, Pi.add_apply, Int.cast_add]
    congr 1
    ring
  have hle (k : {k : Site // k ∈ centredBlock b}) :
      L (e k) = capacityScaledAlias b s τ ν t F z k := by
    obtain ⟨j, hj⟩ := capacity_momentum_same_residue q (hc k)
    change capacityScaledAlias b s τ ν t F q (capacityUnsignedAlias (e k)) = _
    rw [capacityScaledAlias, capacityScaledAlias, hj, he, capacity_poly_periodic]
    have h := periodicRefPrecision_translate s τ ν t (complexAliasMomentum b q (k.val + n)) j
    exact congrArg (fun w => (b : ℂ) ^ 2 * (w + _)) h
  have hfe (k : {k : Site // k ∈ centredBlock b}) : f (e k) = complexAliasWeight b z k := by
    change complexAliasWeight b q (capacityUnsignedAlias (e k)) = _
    rw [← (complexAlias_congr q 0 0 (hc k)).2.1]
    exact (complexAlias_translate b q 0 0 n k.val).2.1.symm
  have h0 : (0 : Site) ∈ centredBlock b := by
    apply Fintype.mem_piFinset.mpr
    intro j
    simp only [Pi.zero_apply, Finset.mem_filter, Finset.mem_Icc, neg_nonpos,
      Int.natCast_nonneg, abs_zero, mul_zero, true_and]
    exact_mod_cast NeZero.pos b
  let k₀ : {k : Site // k ∈ centredBlock b} := ⟨0, h0⟩
  refine ⟨e k₀, ?_, ?_⟩
  · intro k hk
    obtain ⟨l, rfl⟩ := e.surjective k
    rw [hle]
    exact hL l (mem_erase.mpr ⟨fun h => hk (congrArg e (Subtype.ext h)), l.property⟩)
  · have hs : ∑ k ∈ univ.erase (e k₀), f k ^ 2 / L k =
        ∑ k ∈ (centredBlock b).erase 0, complexAliasWeight b z k ^ 2 / capacityScaledAlias b s τ ν t F z k := by
      refine sum_bij' (fun k _ => (e.symm k).val)
        (fun k hk => e ⟨k, mem_of_mem_erase hk⟩) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        exact mem_erase.mpr ⟨fun hh => (ne_of_mem_erase hk) (by
          rw [← e.apply_symm_apply k]; exact congrArg e (Subtype.ext hh)), (e.symm k).property⟩
      · intro k hk
        exact mem_erase.mpr ⟨fun hh => (ne_of_mem_erase hk) (congrArg Subtype.val (e.injective hh)), mem_univ _⟩
      · intro k hk
        exact e.apply_symm_apply k
      · intro k hk
        exact congrArg Subtype.val (e.symm_apply_apply ⟨k, mem_of_mem_erase hk⟩)
      · intro k _
        rw [← e.apply_symm_apply k, hfe, hle]
        simp only [Equiv.symm_apply_apply]
    rw [capacityExtensionDenominator, hle, hfe, hs]
    exact hD

end Phi44.Proofs
