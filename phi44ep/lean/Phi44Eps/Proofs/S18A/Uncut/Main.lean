module

public import Phi44Eps.Statements.S18A.CostStatements
public import Phi44Eps.Statements.S18A.BlockStatements
public import Phi44Eps.Statements.S17.Induction
import Phi44Eps.Proofs.S18A.Uncut.Mean
import Phi44Eps.Proofs.S16.Cost.Start
import Phi44Eps.Proofs.S16.Dependence.RowAverage
import Phi44Eps.Proofs.S16.Identity.Freeze
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S9.Tangent.Moment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 18.4, a rate for the law without cutoff

Paper `l.exist.uncut`, lines 7875–7904. Use the first junction estimate
at length `R / Λ` (instead of `R / 2`). The absolute start and the cost
growth bound provide a bound on the reciprocal rate independent of the torus.
Select `s` and then `T` using this bound, before the torus is given.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Uncut

/-- The two auxiliary lengths in lines 7890 and 7900 can be selected before
choosing a near-critical torus. Here `A` bounds the inverse mobility. -/
private theorem exists_cutoffs {α s₀ ℓ R A D B Cj Cc : ℝ}
    (hα : 0 < α) (hα' : α < 3) (hℓ : 0 < ℓ) :
    ∃ s T : ℝ, ℓ ≤ s ∧ 128 * (A * ℓ ^ α) ≤ s ^ α ∧ 16 * s₀ ^ α ≤ s ^ α ∧
      s ≤ T ∧ R ≤ T ∧ Cj * ℓ ≤ T ∧ Cc * ℓ ≤ T ∧
      D * B * s ^ α * (s / T) ^ ((3 - α) / 12) ≤ ℓ ^ α / 10 := by
  have hpow := tendsto_rpow_atTop hα
  obtain ⟨s, hsℓ, hsA, hs₀⟩ := ((eventually_ge_atTop ℓ).and
    ((hpow.eventually (eventually_ge_atTop (128 * (A * ℓ ^ α)))).and
      (hpow.eventually (eventually_ge_atTop (16 * s₀ ^ α))))).exists
  let β := (3 - α) / 12
  have hβ : 0 < β := by dsimp [β]; linarith
  have hs : 0 < s := hℓ.trans_le hsℓ
  have hℓα := Real.rpow_pos_of_pos hℓ α
  obtain ⟨T, hsT, hRT, hjT, hcT, hTpow⟩ := ((eventually_ge_atTop s).and
    ((eventually_ge_atTop R).and ((eventually_ge_atTop (Cj * ℓ)).and
      ((eventually_ge_atTop (Cc * ℓ)).and
        ((tendsto_rpow_atTop hβ).eventually
          (eventually_ge_atTop (10 * D * B * s ^ α * s ^ β / ℓ ^ α))))))).exists
  refine ⟨s, T, hsℓ, hsA, hs₀, hsT, hRT, hjT, hcT, ?_⟩
  change D * B * s ^ α * (s / T) ^ β ≤ ℓ ^ α / 10
  have hT := hs.trans_le hsT
  have hTp := Real.rpow_pos_of_pos hT β
  rw [Real.div_rpow hs.le hT.le, ← mul_div_assoc]
  apply (div_le_iff₀ hTp).2
  have h := (div_le_iff₀ hℓα).1 hTpow
  linarith only [h]

/-- The bracket in Corollary 16.5 is at most `1/4` by the choice of `s`. -/
private theorem freeze_bracket_le {M : ObsModel} (hM : M.IsAdmissible) {s κ Q : ℝ}
    (hs : 0 < s) (hκ : 0 < κ) (hQ : κ⁻¹ ≤ Q)
    (hsQ : 128 * Q ≤ s ^ M.α) (hs₀ : 16 * M.s₀ ^ M.α ≤ s ^ M.α) :
    √(2 * M.d s / κ) + 2 * (M.s₀ / s) ^ M.α ≤ 1 / 4 := by
  have hsp := Real.rpow_pos_of_pos hs M.α
  have hd : M.d s * s ^ M.α ≤ 1 :=
    SourceTangent.cutMass_mul_rpow_le hM.ε_nonneg hM.ε_le hs
  have h1 : M.d s / κ ≤ 1 / 128 := by
    calc M.d s / κ = (M.d s * s ^ M.α * κ⁻¹) / s ^ M.α := by field_simp
      _ ≤ Q / s ^ M.α := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hd (inv_nonneg.2 hκ.le)).trans (by simpa using hQ)) hsp.le
      _ ≤ 1 / 128 := (div_le_iff₀ hsp).2 (by linarith only [hsQ])
  have h2 : (M.s₀ / s) ^ M.α ≤ 1 / 16 := by
    rw [Real.div_rpow hM.s₀_pos.le hs.le]
    exact (div_le_iff₀ hsp).2 (by linarith only [hs₀])
  have h3 : √(2 * M.d s / κ) ≤ 1 / 8 := by
    apply Real.sqrt_le_iff.2
    constructor
    · norm_num
    · rw [mul_div_assoc]
      linarith only [h1]
  linarith only [h2, h3]

end Uncut

open Uncut in
/-- **Lemma 18.4** (`l.exist.uncut`, paper line 7875). -/
theorem uncutRate_of (h1 : Phi44Eps.CostInverseMobility.Stmt) (_h2 : Phi44Eps.CriticalCostComparison.Stmt)
    (h3 : Phi44Eps.CostComparison.Stmt) : Phi44Eps.UncutRate.Stmt := by
  intro K
  obtain ⟨Cj, hCj, rj, hj⟩ := h1 K
  obtain ⟨p, hp, hc⟩ := h3 K
  obtain ⟨c₁, ⟨Cs, hCs, gs, hgs, Hs⟩, ⟨D, hD, gd, hgd, Hd⟩, ⟨Cm, hCm, gm, hgm, Hm⟩⟩ :=
    ((costStart K).and ((responseRowAverage K).and (obsNaturalSizeMoments K))).exists
  obtain ⟨ro, ho⟩ := eventually_atTop.1 (Hs.and (Hd.and Hm))
  have hg : 0 < min gs (min gd gm) := lt_min hgs (lt_min hgd hgm)
  filter_upwards [hj, hc, forJunctionConstants_small hg] with k hj hc hsmall
  filter_upwards [hj, hc, hsmall, eventually_ge_atTop (2 : ℝ)] with Λ hj hc hsmall hΛ
  obtain ⟨Cc, hCc, rc, hc⟩ := hc
  obtain ⟨_, hsmall⟩ := hsmall.exists
  let gb := JunctionConstants.gbar ⟨k, Λ, 0⟩
  have hgb : gb ≤ min gs (min gd gm) := hsmall.1.2
  let C := 4 * Λ + 2 * Real.exp (Λ / 2)
  have hΛ0 : 0 < Λ := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, max 1 (max ro (max rj rc)), fun Rs hRs => ?_⟩
  simp only [max_le_iff] at hRs
  obtain ⟨⟨es, hes, Hs⟩, ⟨ed, hed, Hd⟩, ⟨em, hem, Hm⟩⟩ := ho Rs hRs.2.1
  obtain ⟨ej, hej, Hj⟩ := hj Rs hRs.2.2.1
  obtain ⟨ec, hec, Hc⟩ := hc Rs hRs.2.2.2
  let e := min (1 / 5 : ℝ) (min (min ej ec) (min es (min ed em)))
  have he : 0 < e := by dsimp [e]; positivity
  have he0 : e ≤ 1 / 5 := min_le_left _ _
  have hej' : e ≤ ej := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hec' : e ≤ ec := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hes' : e ≤ es := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hed' : e ≤ ed := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hem' : e ≤ em := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨e, he, fun ε g s₀ R hR => ?_⟩
  by_cases hpre : 0 < ε ∧ ε ≤ e ∧ Rs ≤ s₀
  swap
  · refine ⟨0, fun lam N _ Rmax _ h => ?_⟩
    exact (hpre ⟨h.ε_pos, h.ε_le, h.Rstar_le⟩).elim
  have hs₀ : 0 < s₀ := zero_lt_one.trans_le (hRs.1.trans hpre.2.2)
  let α := alphaExp ε
  have ha1 : 1 ≤ α := by dsimp [α, alphaExp]; linarith [hpre.1]
  have ha3 : α < 3 := by dsimp [α, alphaExp]; linarith [hpre.2.1.trans he0]
  have ha : 0 < α := one_pos.trans_le ha1
  let ℓ := R / Λ
  have hR0 : 0 < R := (mul_pos hC hs₀).trans_le hR
  have hℓ : 0 < ℓ := div_pos hR0 hΛ0
  have hℓR : ℓ ≤ R := div_le_self hR0.le (by linarith)
  have hℓ₀ : 4 * s₀ ≤ ℓ := by
    apply (le_div_iff₀ hΛ0).2
    dsimp [C] at hR
    nlinarith only [hR, mul_nonneg (Real.exp_pos (Λ / 2)).le hs₀.le]
  let U := Cc * (ℓ / (4 * s₀)) ^ (p * gb)
  let A := Cj * U * Cs
  have hU : 0 < U := mul_pos hCc (Real.rpow_pos_of_pos (by positivity) _)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨s, T, hℓs, hsA, hs₀pow, hsT, hRT, hjT, hcT, herr⟩ :=
    exists_cutoffs (s₀ := s₀) (R := R) (A := A) (D := D) (B := Cm (1 / 6))
      (Cj := Cj) (Cc := Cc) ha ha3 hℓ
  refine ⟨T, fun lam N _ Rmax hTRmax hset => ?_⟩
  let M : ObsModel := ⟨ε, g, lam, N, s₀⟩
  change ObsSetting K Rs e (JunctionConstants.gbar ⟨k, Λ, s₀⟩) Rmax M at hset
  have hM := hset.isAdmissible he0 (zero_lt_one.trans_le hRs.1)
  have hsett : ObsSetting K Rs e gb Rmax M := hset
  have hstart := (Hs M gb Rmax (hgb.trans (min_le_left _ _)) { hsett with ε_le := hsett.ε_le.trans hes' }).2
  have hrows := Hd M gb Rmax (hgb.trans ((min_le_right _ _).trans (min_le_left _ _))) { hsett with ε_le := hsett.ε_le.trans hed' }
  have hmoms := Hm M gb Rmax (hgb.trans ((min_le_right _ _).trans (min_le_right _ _))) { hsett with ε_le := hsett.ε_le.trans hem' }
  have hind := Hj M Rmax { hset with ε_le := hset.ε_le.trans hej' }
  have hcomp := Hc M Rmax { hset with ε_le := hset.ε_le.trans hec' }
  obtain ⟨⟨hL, hcost⟩, -⟩ := hind R T (hℓ₀.trans hℓR) hRT hTRmax
  obtain ⟨-, -, hup⟩ := (hind ℓ T hℓ₀ (hℓs.trans hsT) hTRmax).2 hjT
  have hcostℓ : M.cost ℓ ≤ .ofReal U * .ofReal Cs := by
    exact ((hcomp (4 * s₀) ℓ le_rfl hℓ₀ (hcT.trans hTRmax)).2.1).trans (mul_le_mul_right hstart _)
  have haT : M.invMobAt (.ofReal T) ℓ ≤ A := by
    apply (ENNReal.ofReal_le_ofReal_iff hA.le).1
    calc ENNReal.ofReal (M.invMobAt (.ofReal T) ℓ) ≤ .ofReal Cj * M.cost ℓ := hup
      _ ≤ .ofReal Cj * (.ofReal U * .ofReal Cs) := mul_le_mul_right hcostℓ _
      _ = .ofReal A := by rw [← ENNReal.ofReal_mul hU.le, ← ENNReal.ofReal_mul hCj.le]; congr 1; dsimp [A]; ring
  obtain ⟨-, κ, hκ, hlen⟩ := hL
  have hTbase : ENNReal.ofReal (4 * M.s₀) ≤ .ofReal T := ENNReal.ofReal_le_ofReal (hℓ₀.trans (hℓs.trans hsT))
  have hrate := (lengthBijection M hM (.ofReal T) hTbase).2.2.1 κ hκ
  rw [hlen] at hrate
  have haEq : M.invMobAt (.ofReal T) ℓ = M.invMob (.ofReal T) κ := by rw [ObsModel.invMobAt, hrate]
  have hsl := lengthSlopes M hM (.ofReal T) hTbase κ hκ
  have hMobEq : M.invMob (.ofReal T) κ = (κ * ℓ ^ α)⁻¹ := by rw [hsl.2.2.2.2.1, hlen]; rfl
  have hQ : κ⁻¹ ≤ A * ℓ ^ α := by
    have heq : κ⁻¹ = M.invMob (.ofReal T) κ * ℓ ^ α := by
      rw [hMobEq]
      field_simp [Real.rpow_pos_of_pos hℓ α |>.ne']
    rw [heq, ← haEq]
    exact mul_le_mul_of_nonneg_right haT (Real.rpow_nonneg hℓ.le _)
  have hs : 4 * M.s₀ ≤ s := hℓ₀.trans hℓs
  have hs0 : 0 < s := hℓ.trans_le hℓs
  have hbase : M.IsLongBase ⊤ 0 := ⟨ObsSlopes.isBase_zero hM le_top, le_top⟩
  have hmom (x : TorusSite M.N) :
      Integrable (fun k => M.size T x k ^ (1 / 6 : ℝ)) (M.obsLaw T ⊤ 0) ∧
      ∫ k, M.size T x k ^ (1 / 6 : ℝ) ∂M.obsLaw T ⊤ 0 ≤ Cm (1 / 6) := by
    obtain ⟨hi, hh⟩ := hmoms ⊤ 0 ⟨hbase, Or.inr rfl⟩ T (by change s₀ ≤ T; linarith) le_top hTRmax x (1 / 6) (by norm_num)
    refine ⟨hi, hh.trans_eq ?_⟩
    have hb : 0 < (3 - M.α) / 2 := by change 0 < (3 - α) / 2; linarith
    simp [ENNReal.toReal_top, Real.zero_rpow hb.ne']
  have hmean := mean_response_le hM hs hsT hκ hD (fun k x => hrows s T T hs hsT le_rfl hTRmax κ hκ k x) hmom
  rw [hlen] at hmean
  have hmean' : ∫ q, M.response (.ofReal s) q κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw s ⊤ 0 ≤ ℓ ^ α + ℓ ^ α / 10 :=
    hmean.trans (add_le_add_right herr _)
  have hf := (freezeObservation M hM ⊤ 0 hbase s hs ENNReal.ofReal_lt_top κ hκ (zeroWave M.N)).2.2
  have hb := freeze_bracket_le hM hs0 hκ hQ hsA hs₀pow
  have hslTop := lengthSlopes M hM ⊤ le_top κ hκ
  have hLTop : 0 < M.length ⊤ κ := hslTop.1
  have heTop : M.length ⊤ κ ^ α = M.response ⊤ 0 κ (zeroWave M.N) (zeroWave M.N) := hslTop.2.1
  rw [← heTop] at hf
  have hpTop := Real.rpow_pos_of_pos hLTop α
  have hℓpow := Real.rpow_pos_of_pos hℓ α
  have hlenTop : M.length ⊤ κ ^ α ≤ 2 * ℓ ^ α := by
    have h := (mul_le_mul_of_nonneg_right hb hpTop.le)
    linarith only [hf, h, hmean', hℓpow]
  have hRpow : 2 * ℓ ^ α ≤ R ^ α := by
    have heR : R = Λ * ℓ := by dsimp [ℓ]; field_simp
    rw [heR, Real.mul_rpow hΛ0.le hℓ.le]
    exact mul_le_mul_of_nonneg_right (hΛ.trans (Real.self_le_rpow_of_one_le (by linarith) ha1)) hℓpow.le
  have hlenR := (Real.rpow_le_rpow_iff hLTop.le hR0.le ha).1 (hlenTop.trans hRpow)
  have hmTop : M.invMob (.ofReal T) κ ≤ 2 * M.invMob ⊤ κ := by
    rw [hMobEq, hslTop.2.2.2.2.1]
    change (κ * ℓ ^ α)⁻¹ ≤ 2 * (κ * M.length ⊤ κ ^ α)⁻¹
    have hh : κ * M.length ⊤ κ ^ α ≤ 2 * (κ * ℓ ^ α) := by
      linarith only [mul_le_mul_of_nonneg_left hlenTop hκ.le]
    calc (κ * ℓ ^ α)⁻¹ = 2 * (2 * (κ * ℓ ^ α))⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hκ hpTop) hh) (by norm_num)
  refine ⟨κ, hκ, hlenR, hcost.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [haEq]
  change Real.exp (Λ / 2) * M.invMob (.ofReal T) κ ≤ C * M.invMob ⊤ κ
  calc _ ≤ Real.exp (Λ / 2) * (2 * M.invMob ⊤ κ) := mul_le_mul_of_nonneg_left hmTop (Real.exp_pos _).le
    _ = (2 * Real.exp (Λ / 2)) * M.invMob ⊤ κ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (zero_le_one.trans hslTop.2.2.2.1)

end Phi44Eps.Proofs
