module

import KPZ.Proofs.Sec11.Kernels.Scale
import KPZ.Proofs.Sec11.Units.Scale
public import KPZ.Proofs.Sec11.Disjoint.Chains
public import KPZ.Proofs.Sec11.Disjoint.Mass
public import KPZ.Proofs.Sec11.Disjoint.Scales
import KPZ.Proofs.Sec05.ContactSquare.Separation
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Sec09a.LocalTest.TorusPacking
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-! The finite list of short torus steps, their supported regions, and their mass losses. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.DisjointPaths

def Step (N m n : ℕ) (ε : ℝ) :=
  {p : Fin (n + 1) × Grid N m × Grid N m // dist (point p.2.1) (point p.2.2) ≤ ε / 16}

instance (N m n : ℕ) (ε : ℝ) : Finite (Step N m n ε) :=
  inferInstanceAs (Finite {_p : Fin (n + 1) × Grid N m × Grid N m // _})

noncomputable instance (N m n : ℕ) (ε : ℝ) : Fintype (Step N m n ε) :=
  Fintype.ofFinite _

theorem step_card_le (N m n : ℕ) (ε : ℝ) :
    Fintype.card (Step N m n ε) ≤ (n + 1) * (2 * N * m + 3) ^ 4 := by
  have hc := Fintype.card_le_of_injective
    (fun p : Step N m n ε => p.1) Subtype.val_injective
  simpa only [Fintype.card_prod, Fintype.card_fin, grid_card, ← pow_add] using hc

def edge {N m n : ℕ} {M ε : ℝ} (p : Chain N m n M ε) (i : Fin (n + 1)) : Step N m n ε :=
  ⟨(i, p.1 i.castSucc, p.1 i.succ), p.2.2.2.2 i⟩

variable {η : Mollifier} {Cw ε : ℝ} {N m n : ℕ}

def start (S : KernelScale Cw) (i : Fin (n + 1)) : ℝ :=
  S.T * time n i.castSucc

def finish (S : KernelScale Cw) (i : Fin (n + 1)) : ℝ :=
  S.T * time n i.succ

private theorem duration (S : KernelScale Cw) (i : Fin (n + 1)) :
    finish S i - start S i = S.T / (n + 1 : ℝ) := by
  unfold finish start
  rw [← mul_sub, time_step, mul_one_div]

theorem start_add_two (S : KernelScale Cw) (hT : 2 ≤ S.T / (n + 1 : ℝ)) (i : Fin (n + 1)) :
    start S i + 2 ≤ finish S i := by
  linarith only [duration S i, hT]

def startPoint (S : KernelScale Cw) (η : Mollifier) (e : Step N m n ε) : Plane :=
  S.radius η • point e.1.2.1

def endPoint (S : KernelScale Cw) (η : Mollifier) (e : Step N m n ε) : Plane :=
  S.radius η • point e.1.2.2

def stepRegion (S : KernelScale Cw) (η : Mollifier) (e : Step N m n ε) : Set (ℝ × Plane) :=
  region S.side S.d (start S e.1.1) (finish S e.1.1) (startPoint S η e) (ε * S.radius η / 8)

theorem stepRegion_nonempty (S : KernelScale Cw) (hε : 0 < ε)
    (hT : 2 ≤ S.T / (n + 1 : ℝ)) (e : Step N m n ε) :
    (stepRegion S η e).Nonempty := by
  have ht := start_add_two S hT e.1.1
  refine ⟨(start S e.1.1 + 1, startPoint S η e), ⟨⟨le_rfl, by linarith only [ht]⟩,
    ⟨by linarith, by linarith only [ht]⟩⟩, ?_⟩
  simp only [sub_self]
  have hzero : torusNorm S.side 0 = 0 := Metric.infDist_zero_of_mem (zero_mem_lattice _)
  rw [hzero]
  have hR : 0 ≤ S.radius η := Real.sqrt_nonneg _
  have hd := S.window.d_pos
  positivity

private theorem active_disjoint (S : KernelScale Cw) (hT : 0 < S.T)
    {i j : Fin (n + 1)} (hij : i < j) :
    Disjoint (active (start S i) (finish S i)) (active (start S j) (finish S j)) := by
  have hle : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  have hst : finish S i ≤ start S j :=
    mul_le_mul_of_nonneg_left ((time_strictMono n).monotone hle) hT.le
  exact disjoint_left.2 fun _ hp hq => by linarith only [hp.1.2, hq.1.1, hst]

theorem chain_regions_disjoint (S : KernelScale Cw) (hT : 0 < S.T) (hε : 0 < ε)
    (hcut : S.d ≤ ε * S.radius η) (hside : 4 * (N + (1 : ℝ)) * S.radius η ≤ S.side.toReal)
    {M : ℝ} {p q : Chain N m n M ε} (hpq : separated p q) :
    Disjoint (⋃ e : Set.range (edge p), stepRegion S η e.1)
      (⋃ e : Set.range (edge q), stepRegion S η e.1) := by
  refine disjoint_left.2 ?_
  intro a ha hb
  obtain ⟨⟨_, i, rfl⟩, hi⟩ := mem_iUnion.1 ha
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := mem_iUnion.1 hb
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact disjoint_left.1 (active_disjoint S hT hij) hi.1 hj.1
  · let x := positions p i.castSucc
    let y := positions q i.castSucc
    let R := S.radius η
    have hR := Units.radius_pos (η := η) S hT
    have hea : torusNorm S.side (a.2 - R • x) ≤ ε * R / 8 + S.d / 8 := hi.2
    have heb : torusNorm S.side (a.2 - R • y) ≤ ε * R / 8 + S.d / 8 := hj.2
    have hadd := LocalTest.local_torusNorm_add_le S.side (a.2 - R • y) (-(a.2 - R • x))
    rw [resolvent_torusNorm_neg, show a.2 - R • y + -(a.2 - R • x) = R • x - R • y by abel] at hadd
    have hnx : ‖x‖ ≤ N + (1 / 2 : ℝ) := p.2.1 _
    have hny : ‖y‖ ≤ N + (1 / 2 : ℝ) := q.2.1 _
    have hshort : 2 * ‖R • x - R • y‖ ≤ S.side.toReal := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
      have h := mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans
        (add_le_add hnx hny)) hR.le
      nlinarith only [h, hside, hR]
    rw [ContactSquare.torusNorm_eq_norm_of_short hshort, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le,
      ← dist_eq_norm] at hadd
    have hsep := mul_le_mul_of_nonneg_left (hpq i.castSucc) hR.le
    have hpos : 0 < ε * R := mul_pos hε hR
    linarith only [hea, heb, hadd, hsep, hcut, hpos]
  · exact disjoint_left.1 (active_disjoint S hT hji) hj.1 hi.1

def stepMass (S : KernelScale Cw) (η : Mollifier) (e : Step N m n ε) : S.Ω → ℝ≥0∞ :=
  diskMass η S.d S.v S.ξ (start S e.1.1) (finish S e.1.1)
    (startPoint S η e) (endPoint S η e) (ε * S.radius η / 8)

def stepHeight (S : KernelScale Cw) (η : Mollifier) (e : Step N m n ε) : S.Ω → ℝ :=
  twoEndedHeight η S.d S.v S.ξ (start S e.1.1) (finish S e.1.1)
    (startPoint S η e) (endPoint S η e)

theorem stepMass_version (S : KernelScale Cw) (hT : 2 ≤ S.T / (n + 1 : ℝ))
    (e : Step N m n ε) :
    ∃ g : S.Ω → ℝ≥0∞, Measurable[noiseSigma S.ξ (stepRegion S η e)] g ∧
      g =ᵐ[S.P] stepMass S η e := by
  have hs := start_add_two S hT e.1.1
  exact diskMass_version S.white S.window.d_pos S.window.v_pos.le (KernelEstimates.cutoff_le_side S)
    (by linarith only [hs]) _ _ _

theorem stepMass_upper (S : KernelScale Cw) (hT : 2 ≤ S.T / (n + 1 : ℝ))
    (e : Step N m n ε) :
    ∀ᵐ ω ∂S.P, stepMass S η e ω ≤ ENNReal.ofReal (Real.exp (stepHeight S η e ω)) := by
  have h := (Foundations.twoEndedConvex η S.d S.v S.side S.window.d_pos S.window.v_pos.le
    (KernelEstimates.cutoff_le_side S) S.Ω S.P S.ξ S.white.toIsWhiteNoise _ _ (start_add_two S hT
      e.1.1)).1
  filter_upwards [h] with ω hω
  exact (diskMass_le η S.d S.v S.ξ _ _ _ _ _ ω).trans_eq (hω _ _)

theorem stepMass_bad {δ cs G B C c : ℝ} (hG : HasUniformGrowthBounds η Cw δ cs G)
    (S : KernelScale Cw) (hε : 0 < ε) (hT : 2 ≤ S.T / (n + 1 : ℝ))
    (hA : twoEndedGrowthSize η S.d S.v S.P S.ξ (S.T / (n + 1 : ℝ)) ≤
      B * S.size η (S.T / (n + 1 : ℝ))) (hB : 0 < B) (hC : 0 < C) (hc : 0 < c)
    (e : Step N m n ε)
    (htail : ∀ z : ℝ, 0 ≤ z →
      sampledLaw η S.d S.v S.P S.ξ (Icc (start S e.1.1 + 1) (finish S e.1.1 - 1))
        (start S e.1.1) (finish S e.1.1) (Kernel.const S.Ω (Measure.dirac
          (startPoint S η e, endPoint S η e)))
        {p | ∃ u ∈ Icc (start S e.1.1) (finish S e.1.1),
          z * Real.sqrt ((finish S e.1.1 - start S e.1.1) * twoEndedGrowthSize η S.d S.v S.P S.ξ
            (finish S e.1.1 - start S e.1.1)) <
          ‖p.2 u - startPoint S η e - ((u - start S e.1.1) / (finish S e.1.1 - start S e.1.1)) •
            (endPoint S η e - startPoint S η e)‖} ≤ ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) :
    S.P {ω | stepMass S η e ω < (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (stepHeight S η e ω))} ≤
      ENNReal.ofReal (2 * C * Real.exp (-(c / (256 * G * B)) * ε ^ 2 * (n + 1 : ℝ) ^ (1 + δ))) := by
  let w := (n : ℝ) + 1
  let u := S.T / w
  let A := twoEndedGrowthSize η S.d S.v S.P S.ξ u
  let R := S.radius η
  let a := ε * R / 16
  let b := a / Real.sqrt (u * A)
  have hw : 1 ≤ w := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hu : 0 < u := zero_lt_two.trans_le hT
  have hTpos : 0 < S.T := by
    have he := (lt_div_iff₀ (zero_lt_one.trans_le hw)).1 hu
    rwa [zero_mul] at he
  have hR : 0 < R := Units.radius_pos S hTpos
  have hGpos : 0 < G := zero_lt_one.trans_le hG.2.2.2.1
  have hApos : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  have hb : 0 ≤ b := by dsimp [b, a]; positivity
  have hroot : b * Real.sqrt (u * A) = a := div_mul_cancel₀ _ (Real.sqrt_pos.2 (mul_pos hu hApos)).ne'
  have hxy : dist (startPoint S η e) (endPoint S η e) ≤ a := by
    unfold startPoint endPoint a
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left e.2 hR.le).trans_eq (by ring)
  have hraw := diskMass_bad_le S.white S.window.d_pos S.window.v_pos (KernelEstimates.cutoff_le_side
    S)
    (start_add_two S hT e.1.1) htail hb hxy (by rw [duration]; exact hroot.le)
  rw [show 2 * a = ε * R / 8 by dsimp [a]; ring] at hraw
  have hscale : u * A * (w ^ (1 + δ)) ≤ G * B * R ^ 2 := by
    have hg := size_ratio_lower hG S hw hT
    have hg' := (le_div_iff₀ (Units.size_pos S u)).1 hg
    have hsize : w ^ δ * S.size η u ≤ G * S.size η S.T := by
      rw [mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hGpos] at hg'
      exact hg'.trans_eq (mul_comm _ _)
    have hAs := mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg (zero_lt_one.trans_le hw).le δ)
    have hineq : w ^ δ * A ≤ G * B * S.size η S.T := by
      calc
        _ ≤ w ^ δ * (B * S.size η u) := hAs
        _ = B * (w ^ δ * S.size η u) := by ring
        _ ≤ B * (G * S.size η S.T) := mul_le_mul_of_nonneg_left hsize hB.le
        _ = _ := by ring
    rw [Real.rpow_add (zero_lt_one.trans_le hw), Real.rpow_one, radius_square S hTpos.le]
    calc
      _ = S.T * (w ^ δ * A) := by dsimp [u]; field_simp
      _ ≤ S.T * (G * B * S.size η S.T) := mul_le_mul_of_nonneg_left hineq hTpos.le
      _ = _ := by ring
  have hexp : ε ^ 2 * w ^ (1 + δ) / (256 * G * B) ≤ b ^ 2 := by
    dsimp [b, a]
    rw [div_pow, Real.sq_sqrt (mul_nonneg hu.le hApos.le)]
    apply (div_le_div_iff₀ (by positivity) (mul_pos hu hApos)).2
    have h := mul_le_mul_of_nonneg_left hscale (sq_nonneg ε)
    calc
      _ = ε ^ 2 * (u * A * w ^ (1 + δ)) := by ring
      _ ≤ ε ^ 2 * (G * B * R ^ 2) := h
      _ = _ := by ring
  refine hraw.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity)))
  have h := mul_le_mul_of_nonneg_left hexp hc.le
  change -c * b ^ 2 ≤ -(c / (256 * G * B)) * ε ^ 2 * w ^ (1 + δ)
  linarith only [h, show c * (ε ^ 2 * w ^ (1 + δ) / (256 * G * B)) =
    c / (256 * G * B) * ε ^ 2 * w ^ (1 + δ) by ring]

end KPZ.DisjointPaths
