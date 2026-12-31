module

public import Phi44.Proofs.S8b.Shoot.IntervalState
public import Phi44.Proofs.S8b.Shoot.StepApplication
public import Phi44.Proofs.S8b.Shoot.Running
public import Phi44.Proofs.S8b.Shoot.CoefficientBounds
import Phi44.Proofs.S8b.Shoot.FlowExtend
import Phi44.Proofs.S8b.Shoot.Walls
import Phi44.Proofs.S8b.Shoot.SuccessorInterval
import Phi44.Proofs.S8b.Shoot.WindowNeighborhood
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! A successor step of the shooting induction, paper lines 2299–2322. -/

namespace Phi44.Proofs

open Set Finset

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- At the next level the derivative of the mass is controlled by the
derivative remainder and by the stiffness window. -/
private theorem shooting_next_derivative {m : ℕ} {ν r : ℝ → ℝ} {l D K G g : ℝ}
    (hν : DifferentiableAt ℝ ν l) (hr : DifferentiableAt ℝ r l)
    (hνfit : |ν l - 1| ≤ 1 / 8) (hrfit : |r l| ≤ 1)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (_hG : 0 < G) (hcap : G ≤ 2 * g)
    (hsmall : D * K * (2 * g) ≤ 1 / 2)
    (hz : 0 < zCoord b m ν r l)
    (h : ((b : ℝ) ^ m)⁻¹ ^ 2 * |deriv ν l| ≤ D * (K * G * zCoord b m ν r l)) :
    1 / 4 * ((b : ℝ) ^ m) ^ 2 * zCoord b m ν r l ≤ deriv r l ∧
      deriv r l ≤ 2 * ((b : ℝ) ^ m) ^ 2 * zCoord b m ν r l := by
  let L : ℝ := ((b : ℝ) ^ m) ^ 2
  let z := zCoord b m ν r l
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne b))
  have hL : 0 < L := by dsimp [L]; positivity
  have hLs : L * ((b : ℝ) ^ m)⁻¹ ^ 2 = 1 := by
    dsimp [L]
    rw [← mul_pow, mul_inv_cancel₀ (pow_pos hb₀ _).ne', one_pow]
  have h' := mul_le_mul_of_nonneg_left h hL.le
  rw [← mul_assoc, hLs, one_mul] at h'
  have hg' := (mul_le_mul_of_nonneg_left hcap (mul_nonneg hD hK)).trans hsmall
  have herr : |r l * deriv ν l| ≤ L * z / 2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hrfit).trans (h'.trans ?_)
    have hh := mul_le_mul_of_nonneg_right hg' (mul_nonneg hL.le hz.le)
    nlinarith only [hh]
  exact shooting_mass_derivative hν hr (by linarith only [(abs_le.mp hνfit).1])
    (by linarith only [(abs_le.mp hνfit).2]) hz.le herr

/-- The state at level `j` advances to level `j + 1`. The pointwise
running estimates already hold on the old interval, which lets the
new mass cross both walls before the interval is cut. -/
public theorem shooting_advance {cst : AdmConstants} {s : Stop b cst.θ M}
    {g K K' A Cbar c C D Cmass C₂ B Bsum cstar Cstar : ℝ} {i j : ℕ}
    (hji : j + 1 ≤ i) (hin : i ≤ s.n)
    (hg : 0 < g) (hg₁ : 2 * g ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C)
    (hK' : 0 < K') (hD : 0 ≤ D) (hB : 0 ≤ B) (hCM : 0 ≤ Cmass)
    (hcl : 2 * c ≤ cstar) (hCu : Cstar ≤ C)
    (hmargin : Cmass * (C ^ 2 + A * C) < ((b : ℝ) ^ 2 - 1) * K')
    (hMsmall : (((b : ℝ) ^ 2) * (A + K') + Cmass * (C ^ 2 + A * C)) * g ≤ 1)
    (hpossmall : (B + D * (1 + A / c)) * (2 * g) ≤ 1 / 8)
    (hcoef : ShootingCoefficientBounds b Q cst.θ B Bsum)
    (hRun : ShootingRunningAt b A c C D B Bsum (shootBeta b) g cstar Cstar) :
    let K'' := 2 * K' / c ^ 2
    let A' := max A 1 / c
    4 * C₂ ≤ K'' → D * K'' * (2 * g) ≤ 1 / 2 →
    ShootingStepAt b Q cst K A' K'' g Cmass C₂ D →
    ShootingInterval (Q := Q) s cst g K K' K'' A A' Cbar c C D i j →
    Nonempty (ShootingInterval (Q := Q) s cst g K K' K'' A A' Cbar c C D i (j + 1)) := by
  intro K'' A' hEmax hsmall hstep I
  have hb : 1 < b := by have := s.three_le_b; omega
  have hjn : j < s.n := lt_of_lt_of_le (Nat.lt_of_succ_le hji) hin
  have hK'' : 0 < K'' := by dsimp [K'']; positivity
  let a := shootAllowance b g A i
  let E := Cmass * (C ^ 2 + A * C)
  let S := Ioo I.lo I.hi
  let J := Icc I.α I.β
  have hIJ : J ⊆ S := I.closed_subset_open
  have ha (m : ℕ) (hm : m ≤ i) := shooting_allowance_bounds hb hm hg hA
  have hjA (l : ℝ) (hl : l ∈ S) : a j ≤ A' * I.gm j l :=
    I.allowance j le_rfl (Nat.lt_of_succ_le hji) l hl
  obtain ⟨ν', r', G', hν', hr', hG', ht⟩ :=
    hstep M s j hjn (a j) I.lo I.hi (ha j (by omega)).1 I.massLower
      (I.left.trans (I.interval.trans I.right)) I.massUpper (I.ν j) (I.r j) (I.gm j)
      (fun l hl => ⟨hjA l hl, I.window j le_rfl l hl⟩)
  let ν := Function.update I.ν (j + 1) ν'
  let r := Function.update I.r (j + 1) r'
  let G := Function.update I.gm (j + 1) G'
  have hold (m : ℕ) (hm : m ≤ j) : ν m = I.ν m ∧ r m = I.r m ∧ G m = I.gm m := by
    simp [ν, r, G, show m ≠ j + 1 by omega]
  have hnew : ν (j + 1) = ν' ∧ r (j + 1) = r' ∧ G (j + 1) = G' := by simp [ν, r, G]
  have hU := shooting_extend_unique I.unique (fun l hl => (ht l hl).1)
  have hc' : IsFlowCoords b Q M cst.θ g s.sched (j + 1) S ν r G :=
    shooting_extend_family I.coords (fun l hl => (ht l hl).2.1)
  have hreg (m : ℕ) (hm : m ≤ j + 1) : ContDiffOn ℝ 1 (ν m) S ∧
      ContDiffOn ℝ 1 (r m) S ∧ ContDiffOn ℝ 1 (G m) S := by
    rcases Nat.lt_or_eq_of_le hm with hm' | rfl
    · obtain ⟨hv, hr, hG⟩ := hold m (Nat.le_of_lt_succ hm')
      rw [hv, hr, hG]
      exact I.smooth m (Nat.le_of_lt_succ hm')
    · rw [hnew.1, hnew.2.1, hnew.2.2]
      exact ⟨hν', hr', hG'⟩
  let z (m : ℕ) (l : ℝ) := zCoord b m (ν m) (r m) l
  let β (m : ℕ) (l : ℝ) := betaCoef b m (levelSide Q b M (m + 1)) (ν m l) (s.sched m)
  have hzold (m : ℕ) (hm : m ≤ j) (l : ℝ) : z m l = zCoord b m (I.ν m) (I.r m) l := by
    dsimp [z]
    rw [(hold m hm).1, (hold m hm).2.1]
  have hGold (m : ℕ) (hm : m ≤ j) (l : ℝ) : 0 < c * couplingScale g m :=
    mul_pos hc (shooting_couplingScale_pos hg m)
  have hp (m : ℕ) (hm : m ≤ j) (l : ℝ) (hl : l ∈ J) : 0 < G m l ∧ 0 < z m l := by
    have hh := I.bounds l hl m hm
    rw [(hold m hm).2.2, hzold m hm l]
    refine ⟨(hGold m hm l).trans_le hh.1, ?_⟩
    exact (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)).trans_le hh.2.2.2.1
  have hentry (l : ℝ) (hl : l ∈ J) :=
    I.entry l hl
  have hcoef' (l : ℝ) (hl : l ∈ J) : (∀ k < j + 1, |β k l| ≤ B) ∧
      (∑ k ∈ range (j + 1), |β k l - shootBeta b|) ≤ Bsum := by
    apply hcoef M s (j + 1) hjn (fun k => ν k l)
    intro k hk
    rw [(hold k (Nat.le_of_lt_succ hk)).1]
    have hh := (I.window k (Nat.le_of_lt_succ hk) l (hIJ hl)).2.2.2.2.2.2.1
    exact ⟨by linarith only [(abs_le.mp hh).1], by linarith only [(abs_le.mp hh).2]⟩
  have hlast (l : ℝ) (hl : l ∈ J) :
      ShootingRecurrences (Q := Q) s g A i D ν r G j l ∧
      DerivRemainderLE b (j + 1) (levelSide Q b M (j + 1)) cst.ϱ' (ν' l) (s.sched (j + 1))
        (bareDeriv b (j + 1) (fun s => flowEnergy b Q M s g (j + 1)) l)
        ((K'' * I.gm j l * z j l) / 2 + C₂ * I.gm j l * z j l) := by
    obtain ⟨_, _, _, _, _, _, hνest, hGest, _, hzest⟩ := ht l (hIJ hl)
    obtain ⟨hzest', hR⟩ := hzest (by rw [← hzold j le_rfl]; exact (hp j le_rfl l hl).2)
      (I.bounds l hl j le_rfl).2.2.2.2.2.2.2.2
    refine ⟨?_, ?_⟩
    · dsimp only [ShootingRecurrences]
      rw [hnew.1, hnew.2.1, hnew.2.2, (hold j le_rfl).1, (hold j le_rfl).2.1, (hold j le_rfl).2.2]
      exact ⟨hGest, hzest', hνest⟩
    · rwa [hzold j le_rfl]
  have hpath (l : ℝ) (hl : l ∈ J) (k : ℕ) (hk : k < j + 1) :
      ShootingRecurrences (Q := Q) s g A i D ν r G k l := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
    · have h₀ := hold k hk'.le
      have h₁ := hold (k + 1) hk'
      dsimp only [ShootingRecurrences]
      rw [h₀.1, h₀.2.1, h₀.2.2, h₁.1, h₁.2.1, h₁.2.2]
      exact I.steps l hl k hk'
    · exact (hlast l hl).1
  have hrun (l : ℝ) (hl : l ∈ J) :
      cstar * couplingScale g (j + 1) ≤ G' l ∧ G' l ≤ Cstar * couplingScale g (j + 1) ∧
      G' l < 2 * g ∧ cstar * (1 + g * (j + 1 : ℕ)) ^ (-(1 / 3 : ℝ)) ≤ z (j + 1) l ∧
      z (j + 1) l ≤ Cstar ∧ |ν' l - 1| ≤ 1 / 8 := by
    have h₀ := hold 0 (Nat.zero_le _)
    obtain ⟨hv0, hG0, hz0l, hz0h, _⟩ := hentry l hl
    have hr := hRun i (j + 1) (hji.trans (Nat.le_succ i))
      (fun k => G k l) (fun k => z k l) (fun k => ν k l) (fun k => β k l)
      (by rw [h₀.1]; exact hv0) (hp 0 (Nat.zero_le _) l hl).1
      (by rw [h₀.2.2]; exact hG0) (by rwa [hzold 0 (Nat.zero_le _)]) (by rwa [hzold 0 (Nat.zero_le _)])
      (fun k hk => by
        have hkj := Nat.le_of_lt_succ hk
        have hh := I.bounds l hl k hkj
        refine ⟨?_, ?_, ?_, ?_, (hp k hkj l hl).2, (hcoef' l hl).1 k hk⟩
        · rw [(hold k hkj).2.2]; exact hh.1
        · rw [(hold k hkj).2.2]; exact hh.2.1
        · rw [(hold k hkj).2.2]; exact hh.2.2.1.le
        · rw [(hold k hkj).2.2]; exact hh.2.2.1.le.trans hg₁)
      (hcoef' l hl).2 (fun k hk => hpath l hl k hk)
    simpa only [hnew.1, hnew.2.2] using hr
  have hmassErr (l : ℝ) (hl : l ∈ J) :
      |r' l - (b : ℝ) ^ 2 * I.r j l| ≤ E * couplingScale g j ^ 2 := by
    have hh := (ht l (hIJ hl)).2.2.2.2.2.1
    have hg₀ := (I.window j le_rfl l (hIJ hl)).2.2.2.2.1
    have hgu := (I.bounds l hl j le_rfl).2.1
    have ha' := (ha j (by omega)).2
    have hsq := pow_le_pow_left₀ hg₀.le hgu 2
    have hp := mul_le_mul ha' hgu hg₀.le (mul_nonneg hA (shooting_couplingScale_pos hg j).le)
    have hbound : I.gm j l ^ 2 + a j * I.gm j l ≤ (C ^ 2 + A * C) * couplingScale g j ^ 2 := by
      nlinarith only [hsq, hp]
    exact hh.trans (calc
      _ ≤ Cmass * ((C ^ 2 + A * C) * couplingScale g j ^ 2) :=
        mul_le_mul_of_nonneg_left hbound hCM
      _ = E * couplingScale g j ^ 2 := by dsimp [E]; ring)
  have hwallr (l : ℝ) (hl : l ∈ J) : |I.r j l| ≤ a j + K' * couplingScale g j ^ 2 := by
    obtain ⟨hlo, hhi⟩ := I.walls hl (m := j) le_rfl
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi, (ha j (by omega)).1]⟩
  have hcapr (l : ℝ) (hl : l ∈ J) : |r' l| ≤ 1 := by
    let u := couplingScale g j
    have hu := (shooting_couplingScale_pos hg j).le
    have hug : u ≤ g := (shooting_couplingScale_antitone hg (Nat.zero_le j)).trans_eq (shooting_couplingScale_zero _)
    have hu₂ : u ^ 2 ≤ g := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr (show u ≤ 1 by linarith only [hug, hg₁])), hug]
    have h₁ : a j + K' * u ^ 2 ≤ (A + K') * g := by
      have ha' := (ha j (by omega)).2.trans (mul_le_mul_of_nonneg_left hug hA)
      have hh := mul_le_mul_of_nonneg_left hu₂ hK'.le
      nlinarith only [ha', hh]
    have h₂ : E * u ^ 2 ≤ E * g := mul_le_mul_of_nonneg_left hu₂ (by dsimp [E]; positivity)
    have hh := (abs_add_le (r' l - (b : ℝ) ^ 2 * I.r j l) ((b : ℝ) ^ 2 * I.r j l)).trans
      (add_le_add (hmassErr l hl) (by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]))
    rw [sub_add_cancel] at hh
    exact hh.trans (by
      have hh' := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (b : ℝ))
      have hwall := mul_le_mul_of_nonneg_left (hwallr l hl) (sq_nonneg (b : ℝ))
      change E * u ^ 2 + (b : ℝ) ^ 2 * |I.r j l| ≤ 1
      change (b : ℝ) ^ 2 * |I.r j l| ≤ (b : ℝ) ^ 2 * (a j + K' * u ^ 2) at hwall
      change ((b : ℝ) ^ 2 * (A + K') + E) * g ≤ 1 at hMsmall
      nlinarith only [h₂, hh', hwall, hMsmall])
  have hnext (l : ℝ) (hl : l ∈ J) :
      0 < z (j + 1) l ∧
      1 / 4 * ((b : ℝ) ^ (j + 1)) ^ 2 * z (j + 1) l ≤ deriv r' l ∧
      deriv r' l ≤ 2 * ((b : ℝ) ^ (j + 1)) ^ 2 * z (j + 1) l ∧
      DerivRemainderLE b (j + 1) (levelSide Q b M (j + 1)) cst.ϱ' (ν' l) (s.sched (j + 1))
        (bareDeriv b (j + 1) (fun s => flowEnergy b Q M s g (j + 1)) l) (K'' * G' l * z (j + 1) l) := by
    obtain ⟨hGlo, _, hGcap, hzlo, _, hstiff⟩ := hrun l hl
    have hGnew : 0 < G' l := (mul_pos (by linarith only [hcl, hc]) (shooting_couplingScale_pos hg _)).trans_le hGlo
    have hznew : 0 < z (j + 1) l :=
      (mul_pos (by linarith only [hcl, hc]) (Real.rpow_pos_of_pos (by positivity) _)).trans_le hzlo
    have hpos := hp j le_rfl l hl
    rw [(hold j le_rfl).2.2] at hpos
    have hGg := (I.bounds l hl j le_rfl).2.2.1.le
    have hrec := (hlast l hl).1
    dsimp only [ShootingRecurrences] at hrec
    rw [hnew.2.2, (hold j le_rfl).2.2] at hrec
    obtain ⟨_, _, hProd, _⟩ := shooting_oneStep_positive hpos.1 hpos.2 hg hGg (hGg.trans hg₁)
      hD hB (div_nonneg hA hc.le) (ha j (by omega)).1
      (by
        have hh := (I.bounds l hl j le_rfl).1
        have hh' := mul_le_mul_of_nonneg_left hh (div_nonneg hA hc.le)
        have he : A / c * (c * couplingScale g j) = A * couplingScale g j := by field_simp [hc.ne']
        exact (ha j (by omega)).2.trans (he ▸ hh'))
      ((hcoef' l hl).1 j (Nat.lt_succ_self _)) hpossmall hrec.1 hrec.2.1
    have hR := (hlast l hl).2.mono b (j + 1) (levelSide Q b M (j + 1)) (ε' := K'' * G' l * z (j + 1) l)
      (by
        have h₁ := mul_le_mul_of_nonneg_right hEmax (mul_nonneg hpos.1.le hpos.2.le)
        have h₂ := mul_le_mul_of_nonneg_left hProd hK''.le
        nlinarith only [h₁, h₂])
    have hνd := (ht l (hIJ hl)).2.2.2.2.2.2.2.2.1 _ hR
    have hdν := ((hν'.contDiffAt (isOpen_Ioo.mem_nhds (hIJ hl))).differentiableAt (by norm_num))
    have hdr := ((hr'.contDiffAt (isOpen_Ioo.mem_nhds (hIJ hl))).differentiableAt (by norm_num))
    have hnewz : z (j + 1) l = zCoord b (j + 1) ν' r' l := by dsimp [z]; rw [hnew.1, hnew.2.1]
    have hder := shooting_next_derivative hdν hdr hstiff (hcapr l hl) hD hK''.le hGnew hGcap.le
      hsmall (by rwa [← hnewz]) (by rwa [← hnewz])
    rw [← hnewz] at hder
    exact ⟨hznew, hder.1, hder.2, hR⟩
  have himage := I.image
  rw [((I.smooth j le_rfl).2.1.continuousOn.mono hIJ).image_Icc_of_monotoneOn
    I.interval.le I.monotone.monotoneOn] at himage
  have hwalls : -a j - K' * couplingScale g j ^ 2 ≤ K' * couplingScale g j ^ 2 := by
    linarith only [(ha j (by omega)).1, mul_nonneg hK'.le (sq_nonneg (couplingScale g j))]
  have hleft : -a j - K' * couplingScale g j ^ 2 ∈ Icc (I.r j I.α) (I.r j I.β) := by
    rw [himage]
    exact Set.left_mem_Icc.mpr hwalls
  have hright : K' * couplingScale g j ^ 2 ∈ Icc (I.r j I.α) (I.r j I.β) := by
    rw [himage]
    exact Set.right_mem_Icc.mpr hwalls
  have hα : r j I.α = -a j - K' * couplingScale g j ^ 2 := by
    rw [(hold j le_rfl).2.1]
    exact le_antisymm hleft.1 (I.walls (Set.left_mem_Icc.mpr I.interval.le) le_rfl).1
  have hβ : r j I.β = K' * couplingScale g j ^ 2 := by
    rw [(hold j le_rfl).2.1]
    exact le_antisymm (I.walls (Set.right_mem_Icc.mpr I.interval.le) le_rfl).2 hright.2
  have hsch : s.sched = schedAt b s.n s.θ' := funext s.sched_eq
  obtain ⟨α, β', hα', hαβ, hβ', hwall, hmono, him⟩ := shooting_successor_interval hb hg hA hK' hji hmargin
    I.interval hIJ I.wallSet (by rw [← hsch]; exact hU) (by rw [← hsch]; exact hc')
    (by rw [hnew.2.1]; exact hr')
    (fun l hl => by
      rw [hnew.2.1]
      exact (mul_pos (mul_pos (by norm_num) (by positivity)) (hnext l hl).1).trans_le (hnext l hl).2.1)
    hα hβ (fun l hl => by rw [hnew.2.1, (hold j le_rfl).2.1]; exact hmassErr l hl)
  have hsub : Icc α β' ⊆ J := Icc_subset_Icc hα'.le hβ'.le
  have hwin : ∀ l ∈ Icc α β', 0 < G' l ∧ G' l < 2 * g ∧ |ν' l - 1| < 1 / 4 ∧
      |r' l| < K'' * G' l ^ 2 + a (j + 1) ∧ a (j + 1) < A' * G' l := by
    intro l hl
    obtain ⟨hGlo, _, hGcap, _, _, hν⟩ := hrun l (hsub hl)
    let u := couplingScale g (j + 1)
    have hu := shooting_couplingScale_pos hg (j + 1)
    have hGpos : 0 < G' l := (mul_pos (by linarith only [hcl, hc]) hu).trans_le hGlo
    have hcg : c * u < G' l := by
      have hh := mul_le_mul_of_nonneg_right hcl hu.le
      nlinarith only [hh, hGlo, mul_pos hc hu]
    have hcg₂ := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hcg (by positivity) (by decide : (2 : ℕ) ≠ 0)) hK''
    have he : K'' * (c * u) ^ 2 = 2 * K' * u ^ 2 := by dsimp [K'']; field_simp [hc.ne']
    rw [he] at hcg₂
    have hmem : l ∈ WallSet b Q M cst.θ g s.n s.θ' i A Cbar K' (j + 1) := hwall ▸ hl
    obtain ⟨v, q, G₁, hcoords, hlo, hhi⟩ := hmem.2 (j + 1) le_rfl
    have hx : (v, q, G₁) = (ν' l, r' l, G' l) :=
      (hU (j + 1) le_rfl l (hIJ (hsub hl))).unique (by simpa only [s.sched_eq] using hcoords)
        ((ht l (hIJ (hsub hl))).2.1)
    have hq : q = r' l := congrArg (fun c : ℝ × ℝ × ℝ => c.2.1) hx
    rw [hq] at hlo hhi
    change -a (j + 1) - K' * u ^ 2 ≤ r' l at hlo
    change r' l ≤ K' * u ^ 2 at hhi
    have hrl : |r' l| ≤ a (j + 1) + K' * u ^ 2 := abs_le.mpr
      ⟨by linarith only [hlo], by linarith only [hhi, (ha (j + 1) hji).1]⟩
    have hApos : 0 < max A 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hAA : max A 1 * u < A' * G' l := by
      have hh := (lt_div_iff₀ hc).mpr (show u * c < G' l by simpa only [mul_comm] using hcg)
      dsimp [A']
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm c⁻¹] using mul_lt_mul_of_pos_left hh hApos
    exact ⟨hGpos, hGcap, hν.trans_lt (by norm_num),
      by linarith only [hrl, hcg₂, mul_pos hK' (sq_pos_of_pos hu)],
      ((ha (j + 1) hji).2.trans (mul_le_mul_of_nonneg_right (le_max_left A 1) hu.le)).trans_lt hAA⟩
  obtain ⟨lo, hi, hlo, hhi, hlo₀, hhi₁, hS', hnum⟩ :=
    shooting_window_neighborhood hαβ.le isOpen_Ioo (Ioo_subset_Ioo I.massLower I.massUpper)
      (hsub.trans hIJ) hν'.continuousOn hr'.continuousOn hG'.continuousOn hwin
  refine ⟨⟨α, β', lo, hi, ν, r, G, hαβ, hlo, hhi, hlo₀, hhi₁, hwall,
    (fun m hm l hl => hU m hm l (hS' hl)), (fun m hm l hl => hc' m hm l (hS' hl)),
    ?_, ?_, ?_, hmono, him, ?_, ?_, ?_⟩⟩
  · intro m hm
    obtain ⟨hv, hr, hG⟩ := hreg m hm
    exact ⟨hv.mono hS', hr.mono hS', hG.mono hS'⟩
  · intro m hm l hl
    rcases Nat.lt_or_eq_of_le hm with hm' | rfl
    · obtain ⟨hv, hr, hG⟩ := hold m (Nat.le_of_lt_succ hm')
      rw [hv, hr, hG]
      exact I.window m (Nat.le_of_lt_succ hm') l (hS' hl)
    · rw [hnew.1, hnew.2.1, hnew.2.2]
      obtain ⟨_, hco, hadm, hrem, _⟩ := ht l (hS' hl)
      obtain ⟨hgp, hgu, hn, hr, _⟩ := hnum l hl
      exact ⟨(ha (j + 1) hji).1, hadm, hco, hrem, hgp, hgu.le, hn.le, hr.le⟩
  · intro m hm hmi l hl
    rcases Nat.lt_or_eq_of_le hm with hm' | rfl
    · rw [(hold m (Nat.le_of_lt_succ hm')).2.2]
      exact I.allowance m (Nat.le_of_lt_succ hm') hmi l (hS' hl)
    · rw [hnew.2.2]
      exact (hnum l hl).2.2.2.2.le
  · intro l hl
    rw [(hold 0 (Nat.zero_le _)).1, (hold 0 (Nat.zero_le _)).2.1, (hold 0 (Nat.zero_le _)).2.2]
    exact I.entry l (hsub hl)
  · intro l hl m hm
    rcases Nat.lt_or_eq_of_le hm with hm' | rfl
    · obtain ⟨hv, hr, hG⟩ := hold m (Nat.le_of_lt_succ hm')
      rw [hv, hr, hG]
      exact I.bounds l (hsub hl) m (Nat.le_of_lt_succ hm')
    · rw [hnew.1, hnew.2.1, hnew.2.2]
      have hnewz : z (j + 1) l = zCoord b (j + 1) ν' r' l := by dsimp [z]; rw [hnew.1, hnew.2.1]
      rw [← hnewz]
      obtain ⟨hGl, hGh, hcap, hzl, hzh, _⟩ := hrun l (hsub hl)
      obtain ⟨_, hder₁, hder₂, hR⟩ := hnext l (hsub hl)
      have hh := ht l (hIJ (hsub hl))
      refine ⟨?_, ?_, hcap, ?_, hzh.trans hCu, hder₁, hder₂, hh.2.2.2.2.1, hR⟩
      · exact (mul_le_mul_of_nonneg_right (by linarith only [hcl, hc]) (shooting_couplingScale_pos hg _).le).trans hGl
      · exact hGh.trans (mul_le_mul_of_nonneg_right hCu (shooting_couplingScale_pos hg _).le)
      · exact (mul_le_mul_of_nonneg_right (by linarith only [hcl, hc]) (by positivity)).trans hzl
  · intro l hl k hk
    exact hpath l (hsub hl) k hk

end Phi44.Proofs
