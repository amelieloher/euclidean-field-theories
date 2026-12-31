module

public import SigmaModel.Statements.Reflection.Limits
public import SigmaModel.Proofs.Bg.Laws.Poly.CompactLaws

/-!
# Dyadic plane limits

`DyadicPlaneCompact`, `PlaneLimitAlongDyadic` and `DyadicFullWeakLimit` formalize
the limit arguments of L243–L246, L271–L273, L6582–L6585 and L7307.

-/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel

private theorem dyadicSide_add_three (j : ℕ) : 2 ^ (j + 2) - 3 + 3 = 2 ^ (j + 2) := by
  have : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem dyadicSide_strictMono : StrictMono (fun j : ℕ => 2 ^ (j + 2) - 3) := by
  intro i j hij
  have hi := dyadicSide_add_three i
  have hj := dyadicSide_add_three j
  have hp : 2 ^ (i + 2) < 2 ^ (j + 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  dsimp only
  omega

theorem DyadicPlaneCompact.proof : DyadicPlaneCompact.Stmt := by
  intro n hn β _
  obtain ⟨μ, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq
    (fun j : ℕ => liftedSquareLaw hn β (2 ^ (j + 2) - 3))
  exact ⟨μ, _, dyadicSide_strictMono.comp hψ, fun j => ⟨ψ j + 2, dyadicSide_add_three _⟩, hlim⟩

private theorem planeLimit_tendsto {n : ℕ} (hn : 0 < n) {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsPlaneLimit β μ.1) :
    Tendsto (fun R : ℕ => liftedSquareLaw hn β R) atTop (𝓝 μ) := by
  rw [Bg.CompactLaws.proof]
  intro I f
  refine (hμ I f).congr fun R => ?_
  have hm : Measurable (unfold : Config (Site (R + 3) (R + 3)) n → Config (Site 0 0) n) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  change _ = ∫ q, f (I.restrict q) ∂(Measure.map unfold (torusLaw β (R + 3) (R + 3) n))
  rw [integral_map hm.aemeasurable]
  · rfl
  · exact (f.continuous.comp (Finset.continuous_restrict I)).aestronglyMeasurable

theorem PlaneLimitAlongDyadic.proof : PlaneLimitAlongDyadic.Stmt := by
  intro n hn β μ hμ
  exact ⟨_, dyadicSide_strictMono, fun j => ⟨j + 2, dyadicSide_add_three j⟩,
    (planeLimit_tendsto hn hμ).comp dyadicSide_strictMono.tendsto_atTop⟩

theorem DyadicFullWeakLimit.proof : DyadicFullWeakLimit.Stmt := by
  intro n hn L hLd H mStar hm β μ
  constructor
  · rintro ⟨R, hR, hd, hlim⟩
    obtain ⟨a, rfl⟩ := hLd
    obtain ⟨b, rfl⟩ := hm
    set k := b + a * gridTop n (2 ^ a) H β
    have hunit : 2 ^ b * (2 ^ a) ^ gridTop n (2 ^ a) H β = 2 ^ k := by
      rw [← pow_mul, ← pow_add]
    refine ⟨fun j => R (j + 2 ^ k), fun i j hij => hR (by omega),
      fun j => ⟨hd _, by omega, Nat.one_le_two_pow, ?_⟩,
      hlim.comp (tendsto_add_atTop_nat (2 ^ k))⟩
    rw [hunit]
    obtain ⟨c, hc⟩ := hd (j + 2 ^ k)
    rw [hc]
    refine Nat.pow_dvd_pow 2 ?_
    have h1 : j + 2 ^ k ≤ R (j + 2 ^ k) := hR.id_le _
    have h2 : 2 ^ k ≤ 2 ^ c := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  · rintro ⟨R, hR, hd, hlim⟩
    exact ⟨R, hR, fun j => (hd j).1, hlim⟩

end SigmaModel
