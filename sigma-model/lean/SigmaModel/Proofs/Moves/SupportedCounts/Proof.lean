module

public import SigmaModel.Proofs.Moves.SupportedCounts.Chain
public import SigmaModel.Proofs.Moves.SupportedCounts.Retest
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Moves.EndCounts.EnergySum
public import SigmaModel.Proofs.Moves.PenaltyJets.Regularity
public import SigmaModel.Proofs.Moves.Running.Proof

/-! # CompactSupportedCounts (P2:L1684–1706, L1720, L1762–1767)

The spin moves of a supported word form a certified chain of fine states. The energy count
bounds them per fine centre, `CompactRunningSpin` then keeps the truncated energy at most 5T,
and the temporary rise T/4 of a path stays below 6T. Noise moves are bounded by the local noise
potential. The retest charge bounds the attempts per label. The order of constants is
N₀(kf, c₀), then the switch radius, then N(k, Λ).
The energy count is a hypothesis here, so that this file does not import its proof; it is
supplied in `Closed/CompactSupportedCounts.lean`, which holds `CompactSupportedCounts.proof`.
-/

public section

namespace SigmaModel

open Compact MoveEndCounts

namespace CompactSupportedCounts

/-- Short truncated energy puts the field in the chart τ/8. -/
private theorem chart_of_Ecut {R n : ℕ} [NeZero R] {d : Tests} (hd : d.Valid)
    (hsmall : (8 * d.T) ^ (1 / p) < d.τ / 32) {q : Config (Site R R) n}
    (hq : Ecut d.rate q ≤ 3 * d.T) : q ∈ chart (d.τ / 8) := by
  obtain ⟨_, _, _, _, hτ, _, _, hT, _⟩ := hd
  intro e
  have hp : (0 : ℝ) ≤ 1 / p := by norm_num [p]
  have h := (CompactMargins.chord_le_of_Ecut q d.rate hq e).trans
    (Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 3 * d.T)
      (by linarith : 3 * d.T ≤ 8 * d.T) hp)
  exact lt_of_le_of_lt h (hsmall.trans (by linarith))

private theorem mem_support_of_supported {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obs : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obs n} {a : Attempt rules}
    {z : Config X n × Config Y n} (h : Supported a z) (mark : (rules a.1).Mark)
    (hm : a.2 = some mark) : (z, mark) ∈ (rules a.1).support := by
  unfold Supported at h
  rw [hm] at h
  exact h

/-- At most `N₀` chain steps per fine centre give a bound for the steps near a block. -/
private theorem near_steps_le {g : Grid} (hg : g.Legal) {α : Type*}
    (l : List (g.X × α)) (k N₀ : ℕ)
    (hper : ∀ x, (Finset.univ.filter fun i : Fin l.length =>
      (getElem l i.val i.isLt).1 = x).card ≤ N₀) (o : g.Y) :
    (l.filter fun p => decide (g.index p.1 ∈ ball o (4 * k))).length ≤
      (g.L + 1) ^ 2 * N₀ * (8 * k + 1) ^ 2 := by
  have hS : ((ball o (4 * k)).biUnion g.block).card ≤ (8 * k + 1) ^ 2 * (g.L + 1) ^ 2 := by
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun Y _ =>
      CompactMinimumComparison.block_card_bound g hg Y).trans (Nat.mul_le_mul_right _ ?_)
    exact (MovePotential.ball_card_bound o (4 * k)).trans_eq (by ring)
  rw [length_filter_eq_card]
  refine le_trans (Finset.card_le_mul_card_image_of_maps_to
    (f := fun i : Fin l.length => (getElem l i.val i.isLt).1)
    (t := (ball o (4 * k)).biUnion g.block) ?_ N₀ ?_)
    ((Nat.mul_le_mul_left N₀ hS).trans_eq (by ring))
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp only [decide_eq_true_eq] at h
    exact Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · intro x _
    refine le_trans (Finset.card_le_card ?_) (hper x)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2

/-- A noise potential that pays `c` per move bounds the number of moves. -/
private theorem noise_count_le {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {k m : ℕ} {o : g.Y}
    {z z' : Config g.X n × Config g.Y n} {c ν : ℝ} (hc : 0 < c)
    (hz : ∀ Y, g.noiseChord φ z.1 z.2 Y ≤ 2 * ν)
    (h : c * m + noisePotential g φ k o z' ≤ noisePotential g φ k o z) :
    m ≤ ⌈2 * ν ^ 2 / c⌉₊ * (8 * k + 1) ^ 2 := by
  have h0 : 0 ≤ noisePotential g φ k o z' := Finset.sum_nonneg fun _ _ => by positivity
  have hup : noisePotential g φ k o z ≤ (8 * k + 1 : ℝ) ^ 2 * (2 * ν ^ 2) := by
    have hsum : noisePotential g φ k o z ≤ ∑ _Z ∈ ball o (4 * k), 2 * ν ^ 2 := by
      refine Finset.sum_le_sum fun Z _ => ?_
      have := pow_le_pow_left₀ (show 0 ≤ g.noiseChord φ z.1 z.2 Z from norm_nonneg _) (hz Z) 2
      nlinarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hcard := (MovePotential.ball_card_bound o (4 * k)).trans_eq
      (show (2 * (4 * k) + 1) ^ 2 = (8 * k + 1) ^ 2 by ring)
    exact_mod_cast hcard
  have hceil : 2 * ν ^ 2 ≤ (⌈2 * ν ^ 2 / c⌉₊ : ℝ) * c :=
    (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have hm : (m : ℝ) * c ≤ ((⌈2 * ν ^ 2 / c⌉₊ : ℝ) * (8 * k + 1) ^ 2) * c := by
    have := mul_le_mul_of_nonneg_left hceil (sq_nonneg (8 * k + 1 : ℝ))
    nlinarith
  exact_mod_cast le_of_mul_le_mul_right hm hc

end CompactSupportedCounts

open CompactSupportedCounts in
/-- Counts from the certificates, P2:L1684–1706, L1720, L1762–1767, given the energy count
of P2:L1241–1253. -/
theorem CompactSupportedCounts.proof_of (energy : CompactEnergyMoveCount.Stmt) :
    CompactSupportedCounts.Stmt := by
  intro n hn φ _ L _
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro C c agr hC hc hagr d hd _ hsmall s₀ kf c₀ cnoise hc₀ hcnoise
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hτ1 : d.τ < 1 := hd.2.2.2.2.2.1
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hrate : 0 < min c agr := lt_min hc hagr
  obtain ⟨Cp, hCp, hpen⟩ := CompactPenaltyRegularity.proof n hn d hd (min c agr) hrate
  obtain ⟨N₀, hcount⟩ := energy n hn (C + Cp) (min c agr) (min c agr)
    d.τ (add_pos hC hCp) hrate hrate hτ hτ1 (max s₀ 1) kf c₀ hc₀
  obtain ⟨Dsw, hrun⟩ := CompactRunningSpin.proof n hn d hd hsmall kf N₀ c₀ hc₀
  refine ⟨Dsw, fun k Λ => ?_⟩
  let N := ((L + 1) ^ 2 * N₀ + ⌈2 * d.ν₀ ^ 2 / cnoise⌉₊) * (8 * k + 1) ^ 2
  refine ⟨N, 1 + (1 + Λ * (4 * k + 9) ^ 2) * (2 * k + 1) ^ 2 * N, ?_⟩
  intro g hg hgL htr U hU hUm J _ _ rules paths D hD hrules hΛ r hr word hw
  obtain ⟨hr3, hrν⟩ := hr
  have hR : 3 ≤ g.fine := by
    obtain ⟨h1, h2, h3, _⟩ := hg
    exact h1.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h3)
  have hG : IsRegularEnergy d.τ (C + Cp) (min c agr) (spinEnergy d U) :=
    (hU.weaken hC.le le_rfl (min_le_left _ _)).fun_add (hpen g.fine hR).1
  have hGm : IncrementMatch true d.τ (C + Cp) (min c agr) (max s₀ 1) (spinEnergy d U)
      (spinEnergy d U) :=
    (hUm.weaken hC.le le_rfl (min_le_right _ _) (le_max_left _ _)).fun_add
      ((hpen g.fine hR).2.weaken hCp.le le_rfl le_rfl (le_max_right _ _))
  have hstart : r.1 ∈ chart (d.τ / 8) := chart_of_Ecut hd hsmall hr3
  obtain ⟨l, hl⟩ := exists_wordRecord (g := g) (k := k) (c₀ := c₀) (cnoise := cnoise)
    hτ (fun j => (hrules j).2.1) (fun j => (hrules j).2.2.2.1)
    (fun j => (hrules j).2.2.2.2) word r hstart hw
  -- the chain of spin moves
  let q : Fin (l.length + 1) → Config g.X n :=
    fun i => getElem (r.1 :: l.map Prod.snd) i.val
      (by rw [List.length_cons, List.length_map]; exact i.isLt)
  let y : Fin l.length → g.X := fun i => (getElem l i.val i.isLt).1
  have hcert : ∀ i : Fin l.length,
      SpinCertificate d U kf Dsw c₀ (y i) (q i.castSucc) (q i.succ) :=
    fun i => hl.chain.certificate i
  have hqchart : ∀ i, q i ∈ chart (d.τ / 8) := by
    intro i
    induction i using Fin.induction with
    | zero => exact hstart
    | succ i ih => exact chart_of_certificate hτ (hcert i) ih
  have hper := hcount g.fine hR (spinEnergy d U) hG hGm l.length q y hqchart (fun i => by
    obtain ⟨s, hs, hout, _, hdrop, _⟩ := hcert i
    exact ⟨hdrop, fun z hz => (hout z fun h => hz (ball_mono _ hs h)).symm⟩)
  have henergy := hrun g.fine hR htr U l.length q y hr3 hcert hper
  have hstate : ∀ m, Ecut d.rate (runState r (word.take m)).1 ≤ 5 * d.T ∧
      (runState r (word.take m)).1 ∈ chart (d.τ / 8) := by
    intro m
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hl.mem m)
    have hi' : i < l.length + 1 := by simpa using hi
    have he' : q ⟨i, hi'⟩ = (runState r (word.take m)).1 := he
    rw [← he']
    exact ⟨henergy _, hqchart _⟩
  have hchord : ∀ m Y,
      g.noiseChord φ (runState r (word.take m)).1 (runState r (word.take m)).2 Y ≤
        2 * d.ν₀ := fun m Y => (hl.chords m Y).trans (hrν Y)
  have htouch : ∀ o, (word.filter (touches o)).length ≤ N := by
    intro o
    rw [touches_split]
    have hspin := (hl.spin o).trans (near_steps_le hg l k N₀ hper o)
    rw [hgL] at hspin
    exact (Nat.add_le_add hspin (noise_count_le hcnoise hrν (hl.noise o))).trans_eq
      (by simp only [N]; ring)
  refine ⟨fun m _ => ⟨(hstate m).1.trans (by linarith), hchord m⟩, htouch, fun hreset j => ?_,
    fun hp m mark hm t ht0 ht1 => ?_⟩
  · exact retest_count_le hg.1 rules k D Λ N hD
      (fun j => ⟨(hrules j).1, (hrules j).2.1, (hrules j).2.2.1⟩) hΛ word hreset htouch j
  · have hs := mem_support_of_supported (hw m) mark hm
    have hzτ : (runState r (word.take m.val)).1 ∈ chart d.τ :=
      fun e => ((hstate m.val).2 e).trans (by linarith)
    obtain ⟨_, _, _, _, hnp⟩ := (hrules _).2.2.2.2 _ mark hs hzτ
    obtain ⟨_, hfix, hmono, _⟩ := hnp hp t ht0 ht1
    refine ⟨?_, fun Y => (hmono Y).trans (hchord m.val Y)⟩
    by_cases hkind : (rules word[m].1).kind mark = .noise
    · refine le_of_eq_of_le (congrArg (Ecut d.rate) (hfix hkind)) ?_
      exact (hstate m.val).1.trans (by linarith)
    · obtain ⟨_, _, _, hpath⟩ := (hrules _).2.2.2.1 _ mark hs hzτ hkind
      refine ciSup_le fun x => (hpath hp t ht0 ht1 x).trans ?_
      have h := (CompactMargins.energy_le_Ecut _ d.rate x).trans (hstate m.val).1
      linarith

end SigmaModel
