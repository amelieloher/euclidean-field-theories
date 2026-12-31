module

public import SigmaModel.Proofs.Exp.ResidualTerms.LabelEstimate
public import SigmaModel.Proofs.Exp.ResidualTerms.SiteBudget
public import SigmaModel.Proofs.Exp.ResidualTerms.LoadBudget
public import SigmaModel.Proofs.Exp.ResidualTerms.BallConnectivity

/-!
# The residual kind bound on a regular state (L1621–L1628)

The same envelope bounds all admissible states. Its support is connected,
and the weighted site sum is bounded by the count of connected raw block sets.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical Filter
open scoped Matrix Topology

/-- Absolute bound on the load per raw block. -/
def residualLoad : ℕ := 2 * (ObsLoads.meshCost 100 + 100 + 1)

/-- A uniform degree bound, also allowing all smaller projected link radii. -/
def residualDegree (X : StepData) : ℕ := (2 * X.M + 1) ^ 2

/-- Price for each block in the raw support. -/
noncomputable def residualPrice (X : StepData) (t : ℝ) : ℝ :=
  coefficientPrice t residualLoad (residualDegree X)

theorem residualPrice_ge_one (X : StepData) (t : ℝ) (ht : 0 ≤ t) :
    1 ≤ residualPrice X t := by
  unfold residualPrice coefficientPrice residualDegree
  have h : (1 : ℝ) ≤ Real.exp (t * residualLoad) := Real.one_le_exp (by positivity)
  apply one_le_mul_of_one_le_of_one_le h
  exact_mod_cast (show 1 ≤ 4 * ((2 * X.M + 1) ^ 2) ^ 2 by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity))

private theorem jet_real_cast {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G' : Type}
    {r : ℕ} {u N : ℝ} {f : Config G' n → ℝ} {V : Config G' n}
    (h : JetAt r u f V N) : JetAt r u (fun V => (f V : 𝕜)) V N := by
  let L := RCLike.ofRealCLM (K := 𝕜)
  constructor
  · intro m A
    exact L.contDiff.contDiffAt.comp 0 (h.1 m A)
  · intro m hm A hA
    let g := fun z => f (rotateSpins A z V)
    change ‖iteratedFDeriv ℝ m (L ∘ g) 0 (fun j => Pi.single j 1)‖ ≤ N
    rw [L.iteratedFDeriv_comp_left ((h.1 m A).of_le (by exact_mod_cast hm)) (n := m) le_rfl]
    change ‖((iteratedFDeriv ℝ m g 0 (fun j => Pi.single j 1) : ℝ) : 𝕜)‖ ≤ N
    rw [RCLike.norm_ofReal]
    simpa only [Real.norm_eq_abs] using h.2 m hm A hA

private theorem jet_value {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G' : Type} {n r : ℕ} {u N : ℝ} {f : Config G' n → W} {V : Config G' n}
    (h : JetAt r u f V N) : ‖f V‖ ≤ N := by
  have hh := h.2 0 (Nat.zero_le _) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [iteratedFDeriv_zero_apply] at hh
  change ‖f (rotateSpins (fun i : Fin 0 => Fin.elim0 i) 0 V)‖ ≤ N at hh
  simpa only [rotate_zero] using hh

private theorem jet_zero_of_eventually {G' : Type} {n r : ℕ} {u : ℝ}
    {f : Config G' n → ℝ} {V : Config G' n}
    (h : ∀ m (A : Fin m → G' → Skew n),
      (fun z => f (rotateSpins A z V)) =ᶠ[𝓝 0] (fun _ => 0)) :
    JetAt r u f V 0 := by
  constructor
  · exact fun m A => contDiffAt_const.congr_of_eventuallyEq (h m A)
  · intro m hm A hA
    rw [((h m A).iteratedFDeriv ℝ m).eq_of_nhds]
    simp

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'} (m : ℕ) (K : ℝ) (h : Inputs X m K) (hc : X.T.IsCoarse X.g X.T')

private theorem good_eventually (s : StepState n G G') (S : Finset G') (hg : X.IsGood s S)
    (j : ℕ) (A : Fin j → G' → Skew n) :
    ∀ᶠ z in 𝓝 (0 : Fin j → ℝ), X.IsGood {s with V := rotateSpins A z s.V} S := by
  unfold StepOn.IsGood
  rw [eventually_all_finset]
  intro f hf
  by_cases hm : Sum.inr (Sum.inr f) ∈ s.m
  · simp [hm]
  · have h₁ := spin_smooth A s.V f.1 0
    have h₂ := spin_smooth A s.V (X.T'.tip f) 0
    have hcont : ContinuousAt (fun z => ‖X.T'.diff (rotateSpins A z s.V) f‖) 0 :=
      (h₂.continuous.sub h₁.continuous).norm.continuousAt
    have he := hcont.eventually_lt (g := fun _ => 4 * X.u') continuousAt_const
      (by simpa only [rotate_zero] using hg f hf hm)
    filter_upwards [he] with z hz _
    exact hz

include h hc in
private theorem disconnected_zero (s : StepState n G G') (P : Finset G')
    (q : ℝ) (hq : 1 ≤ q) (hK : 1 ≤ K) (hbig : 1 ≤ X.big)
    (hu : 0 < X.u) (hu' : X.u ≤ X.u') (hu'' : X.u' ≤ 2 * X.u)
    (hsmallU : 162 * X.u ≤ 1) (hsmallμ : (9 : ℝ) ^ 9 * K * X.big ^ m * X.u ≤ 5)
    (hM : 100 * X.g.side ≤ X.M)
    (hreg : wide X.g X.T' X.M 1 P ⊆ s.B) (hgood : X.IsGood s (wide X.g X.T' X.M 1 P))
    (he' : q ^ 2 * K * Real.exp (-(X.M : ℝ) / K) < 1)
    (hres : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      e * B / (1 - e) ≤ B)
    (hsmall : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      B * (650 * B * X.big ^ m * X.u + 16 * (e * B / (1 - e))) ≤ 1 / 8)
    (hdisc : ¬ ((coarseGraph X.T' (X.M / X.g.side)).induce (P : Set G')).Connected)
    (o : G') : X.resExp s o P = 0 := by
  have hs : StateSeries s m K h hc P (X.walkT s P) (fun i => X.coord s.V s.q i)
      (fun i => X.mu s i) := by
    by_cases hn : Nonempty (X.freeIn s P)
    · obtain ⟨i⟩ := hn
      obtain ⟨_, _, hs⟩ := state_estimate s m K h hc P q hq hK hbig hu hu' hu''
        hsmallU hsmallμ hreg hgood 0 0 (by norm_num) (by norm_num)
        (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) he' hres hsmall i
      simp only [rotate_zero] at hs
      exact hs
    · have : IsEmpty (X.freeIn s P) := not_nonempty_iff.mp hn
      exact ⟨fun _ i => isEmptyElim i, fun _ i => isEmptyElim i, fun _ _ i => isEmptyElim i,
        fun _ i => isEmptyElim i, fun _ i => isEmptyElim i, fun _ i => isEmptyElim i⟩
  exact residual_disconnected s m K h hc P q hq hK hM he' hdisc hs o

include h hc in
/-- The exponential residual site bound at one regular step. -/
theorem state_kindLe (t : ℝ) (ht : 0 ≤ t) (hK : 1 ≤ K) (hbig : 1 ≤ X.big) (hp : 0 ≤ X.p)
    (hu : 0 < X.u) (hu' : X.u ≤ X.u') (hu'' : X.u' ≤ 2 * X.u)
    (hsmallU : 162 * X.u ≤ 1) (hsmallμ : (9 : ℝ) ^ 9 * K * X.big ^ m * X.u ≤ 5)
    (hμ₀ : K * X.big ^ m * X.u ≤ 1)
    (hM : 100 * X.g.side ≤ X.M) (hM' : 1 ≤ X.M') (hMM' : X.M' ≤ X.M ∧ X.M ≤ 2 * X.M')
    (hb : 1 ≤ X.b)
    (he' : residualPrice X.toStepData t ^ 2 * K * Real.exp (-(X.M : ℝ) / K) < 1)
    (hres : let B := residualPrice X.toStepData t ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      e * B / (1 - e) ≤ B)
    (hsmall : let B := residualPrice X.toStepData t ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      B * (650 * B * X.big ^ m * X.u + 16 * (e * B / (1 - e))) ≤ 1 / 8)
    (r : ℕ) (hr : r ≤ 8) :
    let q := residualPrice X.toStepData t
    X.KindLe r .res t (2 * labelBudget (X := X) K q * (40401 * X.big ^ 2)) := by
  intro q
  let H := coarseGraph X.T' (X.M / X.g.side)
  let Δ := residualDegree X.toStepData
  let B := labelBudget (X := X) K q
  let w := fun o P => rootEnvelope H t residualLoad B Δ (o, P)
  have hq : 1 ≤ q := residualPrice_ge_one _ t ht
  have hB : 0 ≤ B := by
    have hden : 0 < 1 - q ^ 2 * K * Real.exp (-(X.M : ℝ) / K) := by linarith
    dsimp [B, labelBudget, stateBudget]
    positivity
  have hΔ : 1 ≤ Δ := Nat.one_le_iff_ne_zero.mpr (by dsimp [Δ, residualDegree]; positivity)
  have hdeg (x : G') : H.degree x ≤ Δ := by
    refine (coarseGraph_degree X.T' _ x).trans ?_
    dsimp [Δ, residualDegree]
    gcongr
    exact Nat.div_le_self _ _
  have hsupp (o : G') (P : Finset G') (ho : o ∈ P) :
      X.supp (.term .res o P 0) = wide X.g X.T' X.M 20 P := by
    simp [StepOn.supp, StepOn.place, StepLabel.IsMark, Finset.insert_eq_of_mem ho]
  have hload (p : G' × Finset G') (ho : p.1 ∈ p.2) (hc' : (H.induce (p.2 : Set G')).Connected) :
      (X.T'.load X.M' (X.supp (.term .res p.1 p.2 0)) : ℝ) ≤ residualLoad * p.2.card := by
    rw [hsupp _ _ ho]
    exact_mod_cast load_connected_near X.T' 100 X.M' (by omega) H
      (fun x y hxy => (hxy.2.trans (Nat.div_le_self _ _)).trans (by omega))
      p.2 (wide X.g X.T' X.M 20 p.2) ⟨p.1, ho⟩ hc'
      (fun x hx => wide_near X.T' X.g X.M X.M' h.grid.side_pos hM' hMM'.2 p.2 x hx)
  have hsite := rootEnvelope_siteLe X.T' H X.M' Δ hΔ hdeg t residualLoad B
    (40401 * X.big ^ 2) ht hB (fun p : G' × Finset G' => X.supp (.term .res p.1 p.2 0))
    hload ?_
  · refine ⟨w, ⟨fun o P => rootEnvelope_nonneg H t residualLoad B Δ hB (o, P), ?_, ?_, ?_⟩,
      hsite⟩
    · intro o P hne
      have hp : o ∈ P ∧ (H.induce (P : Set G')).Connected := by
        by_contra hn
        exact hne (by simp [w, rootEnvelope, hn])
      rw [hsupp o P hp.1]
      exact wide_connected X.T' X.g X.M (X.M / X.g.side) 20
        (by
          have hs : 0 < (X.g.side : ℝ) := by exact_mod_cast h.grid.side_pos
          have hh : ((X.M / X.g.side : ℕ) : ℝ) ≤ X.M / X.g.side := by
            apply (le_div_iff₀ hs).mpr
            exact_mod_cast Nat.div_mul_le_self X.M X.g.side
          rw [mul_div_assoc]
          linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) X.M) hs.le]) P hp.2
    · intro s o P hsub hgood _
      obtain ⟨hreg, hg⟩ := (show wide X.g X.T' X.M 1 P ⊆ s.B ∧
          X.IsGood s (wide X.g X.T' X.M 1 P) from by
        have hh : wide X.g X.T' X.M 1 P ⊆ X.supp (.term .res o P 0) := by
          simp only [StepOn.supp, StepOn.place, StepLabel.IsMark]
          exact wide_mono (by norm_num) (Finset.subset_insert _ _)
        exact ⟨hh.trans hsub, good_mono X hh hgood⟩)
      by_cases ho : o ∈ P
      · by_cases hconn : (H.induce (P : Set G')).Connected
        · have hj := label_real_jet s m K h hc P q hq hK hbig hu hu' hu'' hsmallU hsmallμ hμ₀
            hM hp hreg hg he' hres hsmall r hr o
          have hv := jet_value (jet_real_cast (𝕜 := 𝕜) hj)
          simpa [w, rootEnvelope, ho, hconn, q, residualPrice, Δ, B, StepOn.expo] using hv
        · have hz := disconnected_zero m K h hc s P q hq hK hbig hu hu' hu'' hsmallU
            hsmallμ hM hreg hg he' hres hsmall hconn o
          simp [StepOn.expo, hz, w, rootEnvelope, ho, hconn]
      · simp [StepOn.expo, residual_root_absent s m K h hc P s.V o ho, w, rootEnvelope, ho]
    · intro s o P hsub hgood _ _
      have hh : wide X.g X.T' X.M 1 P ⊆ X.supp (.term .res o P 0) := by
        simp only [StepOn.supp, StepOn.place, StepLabel.IsMark]
        exact wide_mono (by norm_num) (Finset.subset_insert _ _)
      have hreg := hh.trans hsub
      have hg := good_mono X hh hgood
      by_cases ho : o ∈ P
      · by_cases hconn : (H.induce (P : Set G')).Connected
        · have hj := label_real_jet s m K h hc P q hq hK hbig hu hu' hu'' hsmallU hsmallμ hμ₀
            hM hp hreg hg he' hres hsmall r hr o
          simpa [w, rootEnvelope, ho, hconn, q, residualPrice, Δ, B, StepOn.expo] using
            jet_real_cast (𝕜 := 𝕜) hj
        · have hj : JetAt r X.u' (fun V => X.resExp {s with V := V} o P) s.V 0 :=
            jet_zero_of_eventually (fun j A =>
              (good_eventually s (wide X.g X.T' X.M 1 P) hg j A).mono
                fun z hz => disconnected_zero m K h hc {s with V := rotateSpins A z s.V} P
                  q hq hK hbig hu hu' hu'' hsmallU hsmallμ hM hreg hz he' hres hsmall hconn o)
          simpa [w, rootEnvelope, ho, hconn, StepOn.expo] using jet_real_cast (𝕜 := 𝕜) hj
      · have hj : JetAt r X.u' (fun V => X.resExp {s with V := V} o P) s.V 0 :=
          jet_zero_of_eventually (fun j A => Filter.Eventually.of_forall fun z =>
            residual_root_absent s m K h hc P (rotateSpins A z s.V) o ho)
        simpa [w, rootEnvelope, ho, StepOn.expo] using jet_real_cast (𝕜 := 𝕜) hj
  · intro y
    let R := graphBall X.T' (100 * X.M') y
    refine ⟨R, ?_, ?_⟩
    · have hh := graphBall_card X.T' (100 * X.M') y
      have hh' : (R.card : ℝ) ≤ (2 * (100 * (X.M' : ℝ)) + 1) ^ 2 := by exact_mod_cast hh
      have hM₁ : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hMM'.1
      have hM₂ : (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith
      refine hh'.trans ?_
      calc
        _ ≤ (201 * X.big) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = _ := by ring
    · intro p ho hy
      rw [hsupp _ _ ho] at hy
      obtain ⟨x, hx, hxy⟩ := wide_near X.T' X.g X.M X.M' h.grid.side_pos hM' hMM'.2 p.2 y hy
      have hxR : x ∈ R := (graphBall_mem X.T').mpr ((ObsLoads.graphDist_symm X.T' x y) ▸ hxy)
      exact fun hdis => Finset.disjoint_left.mp hdis hx hxR

end SigmaModel.ResidualWalks


