module

public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S9.Flow.CovarianceEntries
import Phi44.Proofs.S9.Flow.EntryFit
import Mathlib.Tactic.Linarith

/-!
# Convergence of the level-zero tuned coordinates

Step 1 of Proposition 9.5, paper line 2936. The mass convergence of
the tuned tori and the first observation's scalar Gaussian variance
limit determine the limiting coupling.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

private theorem schedule_zero {b : ℕ} [NeZero b] (θ : ℝ) (M : ℕ) :
    schedAt b M θ 0 = θ / ((b : ℝ) ^ M) ^ 2 := by
  rw [schedAt, Nat.cast_zero, zero_sub, mul_neg, zpow_neg,
    show (2 * (M : ℤ)) = ↑(M * 2 : ℕ) by push_cast; ring, zpow_natCast, pow_mul,
    div_eq_mul_inv]

/-- At every tuned setup, the zeroth stiffness tends to one and the
zeroth coupling converges for every family with the paper's coordinates. -/
public theorem criticalFlow_tuned_entry_limit (hTune : TunedMass.Stmt) (hTori : TunedTori.Stmt)
    (hAlias : GaussianReference.alias.Stmt) (hTotals : ReferenceTotals.partRef.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (lam : ℕ → ℝ) (ν coup : ℕ → ℕ → ℝ),
        (∀ M, 1 ≤ M → IsTunedMass D.b D.Q M D.θ g D.Cbar D.K' (lam M)) →
        (∀ M, 1 ≤ M → ∃ r : ℕ → ℝ → ℝ,
          IsFlowCoords D.b D.Q M D.θ g (schedAt D.b M D.θ) M {lam M}
            (fun j _ => ν M j) r (fun j _ => coup M j)) →
        Tendsto (fun M => ν M 0) atTop (𝓝 1) ∧ ∃ c, Tendsto (fun M => coup M 0) atTop (𝓝 c) := by
  unfold TunedMass.Stmt at hTune
  unfold TunedTori.Stmt TunedSetup.Eventually at hTori
  unfold TunedSetup.Eventually
  obtain ⟨ϱ, hTune⟩ := hTune.exists
  filter_upwards [hTune, hTori] with κ hTune hTori
  obtain ⟨δ, hTune⟩ := hTune.exists
  obtain ⟨Λ, hTune⟩ := hTune.exists
  obtain ⟨ϱ', hTune⟩ := hTune.exists
  filter_upwards [hTune, hTori, eventually_ge_atTop (3 : ℕ)] with b hTune hTori hb
  intro bpos ho
  let : NeZero b := ⟨bpos.ne'⟩
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hθevent : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 1 / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hTune ho, hTori bpos ho, hθevent] with θ hTune hTori hθsmall
  obtain ⟨Λ', hTune⟩ := hTune.exists
  obtain ⟨ς, hTune⟩ := hTune.exists
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨K, c, hc, C, hC, hTune⟩ := (hTune Q hratio).exists
  filter_upwards [hTune, hTori Q Qpos hratio, eventually_ge_atTop (0 : ℝ)] with Cbar hTune hTori hCbar
  filter_upwards [hTune, hTori] with K' hTune hTori
  have hg1 : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  have hg2 : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 / (Cbar + 1) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < 1 / (Cbar + 1)))
  filter_upwards [hTune, hTori, self_mem_nhdsWithin, hg1, hg2] with g hTune hTori hg hg1 hg2
  have hg0 : 0 < g := hg
  intro lam ν coup hLam hCoords
  have hLamLim := (hTori lam hLam).1
  let N (M : ℕ) := levelSide Q b M 0
  let t (M : ℕ) := schedAt b M θ 0
  have hband (M : ℕ) (hM : 1 ≤ M) : -1 ≤ lam M := by
    have h := (hLam M hM).1.1
    change |lam M - bandCentre (t M)| ≤ Cbar * g at h
    have ht0 : 0 ≤ t M := by
      change 0 ≤ schedAt b M θ 0
      rw [schedule_zero]
      exact div_nonneg hratio.1.le (sq_nonneg _)
    have ht1 : t M ≤ θ := by
      change schedAt b M θ 0 ≤ θ
      rw [schedule_zero]
      exact div_le_self hratio.1.le (one_le_pow₀ (one_le_pow₀ hb₁))
    have hcenter : 0 ≤ bandCentre (t M) := by
      unfold bandCentre
      exact div_nonneg ht0 (by linarith only [ht1, hθsmall])
    have hg' := (lt_div_iff₀ (show 0 < Cbar + 1 by linarith only [hCbar])).1 hg2
    linarith only [(abs_le.mp h).1, hcenter, hg', hg0]
  have hfit : ∀ᶠ M in atTop, ν M 0 = 1 ∧ ∃ r,
      IsCoords b 0 (N M) θ (t M) (firstEnergy (N M) (lam M) g) 1 r (coup M 0) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    let s := Stop.last b θ M hM hb ho hratio.1
    obtain ⟨α, β, hα, hβ, hUniq, hInfo⟩ := (hTune M s).2 (lam M) (hLam M hM)
    obtain ⟨ν', r', g', hAll⟩ := hUniq.exists_isFlowCoords
    obtain ⟨r, hr⟩ := hCoords M hM
    have hBase := hAll 0 (Nat.zero_le _) (lam M) ⟨hα, hβ⟩
    have hUser := hr 0 (Nat.zero_le _) (lam M) (Set.mem_singleton _)
    have hEq : (ν' 0 (lam M), r' 0 (lam M), g' 0 (lam M)) =
        (ν M 0, r 0 (lam M), coup M 0) :=
      (hUniq 0 (Nat.zero_le _) (lam M) ⟨hα, hβ⟩).unique hBase hUser
    have hν' := (hInfo ν' r' g' hAll).2.1
    have hν : ν M 0 = 1 := (congrArg Prod.fst hEq).symm.trans hν'
    exact ⟨hν, r 0 (lam M), by simpa only [hν, flowEnergy] using hUser⟩
  refine ⟨tendsto_const_nhds.congr' (hfit.mono fun _ h => h.1.symm), ?_⟩
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hb'
  have hNat : Tendsto N atTop atTop := by
    have hpowNat : Tendsto (fun n : ℕ => b ^ n) atTop atTop := by
      rw [← tendsto_natCast_atTop_iff (R := ℝ)]
      simpa only [Function.comp_def, Nat.cast_pow] using hpow
    apply tendsto_atTop_mono (fun n => ?_) hpowNat
    simp only [N, levelSide, Nat.sub_zero]
    exact Nat.le_mul_of_pos_left _ Qpos
  have htLim : Tendsto t atTop (𝓝 0) := by
    have hh := ((tendsto_inv_atTop_zero.comp hpow).pow 2).const_mul θ
    simpa only [t, schedule_zero, inv_pow, div_eq_mul_inv, zero_pow two_ne_zero, mul_zero, Function.comp_def] using hh
  have hEven (M : ℕ) : Even (N M) := by
    exact hratio.2.2.1.mul_right _
  have ht (M : ℕ) : t M ∈ Set.Ioc (0 : ℝ) 1 := by
    change schedAt b M θ 0 ∈ Set.Ioc (0 : ℝ) 1
    rw [schedule_zero]
    have hpow₀ : 0 < ((b : ℝ) ^ M) ^ 2 := by positivity
    exact ⟨div_pos hratio.1 hpow₀,
      (div_le_self hratio.1.le (one_le_pow₀ (one_le_pow₀ hb₁))).trans
        (by linarith only [hθsmall])⟩
  have hT (M : ℕ) : 1 ≤ t M * (N M : ℝ) ^ 2 := by
    change 1 ≤ schedAt b M θ 0 * (levelSide Q b M 0 : ℝ) ^ 2
    rw [mul_comm, criticalFlow_tuned_mass_identity (Nat.zero_le M)]
    have hh := (div_le_iff₀ hratio.1).mp hratio.2.2.2
    rw [mul_comm θ]
    nlinarith only [hh, show (3 : ℝ) ≤ b by exact_mod_cast hb]
  have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have hZero := criticalFlow_tuned_zeroMode (Q := Q) (show 1 < b by omega) 0 hratio.1
  obtain ⟨s, hs⟩ := criticalFlow_covarianceEntries_limit hb ho 0 hAlias hNat hEven
    (ν := fun _ => 1) (t := t) (ν₀ := 1) (fun _ => h1) ht tendsto_const_nhds
    htLim hZero (0 : Site) (0 : Site)
  have hs' : Tendsto (fun M => refCov b 0 (N M) 1 (t M) 0 0) atTop (𝓝 s) := by
    simpa only [Pi.zero_apply, Int.cast_zero, ← Pi.zero_def] using hs
  obtain ⟨c', hc', C', hC', hTotals⟩ := hTotals
  apply criticalFlow_entry_coupling_limit hg0 hg1.le hLamLim hs'
  filter_upwards [hfit, eventually_ge_atTop 1] with M hM hn
  have hdata := hTotals b hb ho (N M) (hEven M) 0 1 h1 (t M) (ht M) (hT M)
  have hp := hdata.2.2.2.2.2.2.1
  simp only [tau, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, inv_one, one_pow] at hp
  exact ⟨hband M hn, hdata.1, hp, hM.2⟩

end Phi44.Proofs
