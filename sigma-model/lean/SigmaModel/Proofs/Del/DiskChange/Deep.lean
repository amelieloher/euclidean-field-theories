module

public import SigmaModel.Proofs.Del.DiskChange.DeepTools
import SigmaModel.Proofs.Hist.ObservationKernel.Tools

/-!
# Assembly of p.del.disk
p.del.disk for i ≥ k from the named statements. P2:L4380-4395, L4517-4533.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

/-- The branch i ≥ k of `DelDiskAt`. -/
def DiskDeepAt {L : ℕ} (r : Rules 3 L) (b₁ k : ℕ) (u c η ratio scale C H β : ℝ)
    (ψ : ℝ → ℝ) (frame : Sph 3 → Sph 3) (R : ℕ) : Prop :=
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ i : Fin ((r.schedule H β R).J+1), k ≤ i.val →
      let j : Fin ((r.schedule H β R).J+1) :=
        ⟨i.val-k, by have := i.isLt; omega⟩
      let U := Ucost D r.φ r.t r.Kvel u c K f
      let flow := ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
        (fun l => i.val-k ≤ l.val ∧ l.val < i.val), ENNReal.ofReal (U l)
      Qcost D r.t b₁ K f i ≤ ENNReal.ofReal (C * Real.exp (η*D.b i.val)) *
        (flow + (ENNReal.ofReal (Pcost D r.φ r.t r.Kvel K f j) +
          ENNReal.ofReal (Real.exp (-4*Real.pi*D.b j.val)) *
            Jcost (r := r) D ψ ratio scale frame K f j))

theorem ofReal_five {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal (a*(a*(b*(c*d)))) = ENNReal.ofReal a*(ENNReal.ofReal a*(ENNReal.ofReal b*
      (ENNReal.ofReal c*ENNReal.ofReal d))) := by
  rw [ENNReal.ofReal_mul ha,ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb,ENNReal.ofReal_mul hc]

/-- The last numerical step. -/
theorem deep_numbers {A₁ B₁ Cb G₁ N₁ η bi bj P : ℝ} (hA : 0 < A₁) (hB : 0 < B₁)
    (hC : 0 < Cb) (hG : 0 < G₁) (hN : 0 < N₁) (hη : 0 < η) (hbi : 0 ≤ bi) (hj : bj ≤ 2*bi)
    {X J F : ℝ≥0∞} (hX : X ≤ ENNReal.ofReal (G₁*P)) :
    ENNReal.ofReal (A₁*Real.exp (η*bi/16)) *
      (ENNReal.ofReal (A₁*Real.exp (η*bi/16)) *
        (ENNReal.ofReal (B₁*Real.exp (7*(η/1000)*bj)) * (ENNReal.ofReal N₁ * (X+J))) +
        ENNReal.ofReal Cb*F) ≤
      ENNReal.ofReal ((A₁*A₁*B₁*N₁*(G₁+1)+A₁*Cb)*Real.exp (η*bi)) *
        (F+(ENNReal.ofReal P+J)) := by
  have e1 : Real.exp (η*bi/16)*Real.exp (η*bi/16)*Real.exp (7*(η/1000)*bj) ≤
      Real.exp (η*bi) := by
    rw [← Real.exp_add,← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg hη.le hbi]
  have e2 : Real.exp (η*bi/16) ≤ Real.exp (η*bi) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hη.le hbi])
  have hE := Real.exp_pos (η*bi)
  have h1 : X+J ≤ ENNReal.ofReal (G₁+1) * (ENNReal.ofReal P+J) := by
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine hX.trans ?_
      rw [ENNReal.ofReal_mul hG.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
    · calc J = 1*J := (one_mul J).symm
        _ ≤ _ := mul_le_mul_left (by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)) _
  have h2 : ENNReal.ofReal (A₁*Real.exp (η*bi/16)) *
      (ENNReal.ofReal (A₁*Real.exp (η*bi/16)) *
        (ENNReal.ofReal (B₁*Real.exp (7*(η/1000)*bj)) * (ENNReal.ofReal N₁ * (X+J)))) ≤
      ENNReal.ofReal ((A₁*A₁*B₁*N₁*(G₁+1))*Real.exp (η*bi)) * (ENNReal.ofReal P+J) := by
    calc _ ≤ ENNReal.ofReal (A₁*Real.exp (η*bi/16)) *
          (ENNReal.ofReal (A₁*Real.exp (η*bi/16)) *
            (ENNReal.ofReal (B₁*Real.exp (7*(η/1000)*bj)) * (ENNReal.ofReal N₁ *
              (ENNReal.ofReal (G₁+1) * (ENNReal.ofReal P+J))))) := by gcongr
      _ = ENNReal.ofReal ((A₁*Real.exp (η*bi/16))*((A₁*Real.exp (η*bi/16))*
            ((B₁*Real.exp (7*(η/1000)*bj))*(N₁*(G₁+1))))) * (ENNReal.ofReal P+J) := by
          rw [ofReal_five (by positivity) (by positivity) hN.le]
          ring
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have : (0:ℝ) ≤ A₁*A₁*B₁*N₁*(G₁+1) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left e1 this]
  have h3 : ENNReal.ofReal (A₁*Real.exp (η*bi/16)) * (ENNReal.ofReal Cb*F) ≤
      ENNReal.ofReal ((A₁*Cb)*Real.exp (η*bi)) * F := by
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : (0:ℝ) ≤ A₁*Cb := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e2 this]
  rw [mul_add]
  calc _ ≤ ENNReal.ofReal ((A₁*A₁*B₁*N₁*(G₁+1))*Real.exp (η*bi)) * (ENNReal.ofReal P+J) +
        ENNReal.ofReal ((A₁*Cb)*Real.exp (η*bi)) * F := add_le_add h2 h3
    _ ≤ ENNReal.ofReal ((A₁*A₁*B₁*N₁*(G₁+1)+A₁*Cb)*Real.exp (η*bi)) * (ENNReal.ofReal P+J) +
        ENNReal.ofReal ((A₁*A₁*B₁*N₁*(G₁+1)+A₁*Cb)*Real.exp (η*bi)) * F := by
        refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        · refine mul_le_mul_of_nonneg_right ?_ hE.le
          have : 0 < A₁*Cb := by positivity
          linarith
        · refine mul_le_mul_of_nonneg_right ?_ hE.le
          have : 0 < A₁*A₁*B₁*N₁*(G₁+1) := by positivity
          linarith
    _ = _ := by ring

theorem disk_deep (hF : DelChildFaces.Stmt) (hL : DelRefinedLaws.Stmt)
    (hP : DelRefinedPaths.Stmt) (hE : DelBallPathEnvelope.Stmt) (hB : DelProductBalls.Stmt)
    (hC : DelCombinedCost.Stmt) (hT : DelLevelTests.Stmt) (hS : CompactScheduleLegal.Stmt)
    (hG : CompactLawGuards.Stmt) (hA : GradAllOmissionGradients.Stmt) :
    ∀ (L : ℕ) (r : Rules 3 L), r.Valid →
    ∀ b₁ : ℕ, r.moveRadius ≤ b₁ →
    ∀ (a : ℝ), 0 < a →
    ∃ uMax cMax : ℝ, 0 < uMax ∧ 0 < cMax ∧
    ∀ (u c : ℝ), 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∀ η : ℝ, 0 < η → η < min (c/10) (1/10) →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ (k : ℕ) (C H₀ : ℝ), 1 ≤ k ∧ 0 < C ∧ scale^2 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    DiskDeepAt r b₁ k u c η ratio scale C H β ψ frame R := by
  intro L r hr b₁ hb₁ a ha
  have hα : 0 < r.α := hr.2.2.2.2.2.2.2.2.2.1
  have hmb : 0 < r.metricBound := by
    have hr' := hr
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h,-⟩ := hr'
    linarith
  have ht : r.t.Valid := hr.2.2.2.2.1
  have hC1 : 0 < r.C₁ := by
    have hr' := hr
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h,-⟩ := hr'
    exact h
  obtain ⟨uM,cM,C₀,t₀,huM,hcM,hC₀,ht₀,hL⟩ := hL L r hr b₁ hb₁ a ha
  refine ⟨min uM (r.α/16),cM,lt_min huM (by linarith),hcM,?_⟩
  intro u c hu hu' hc hc' ψ hψ frame hf η hη hη'
  have hη1 : η < 1/10 := hη'.trans_le (min_le_right _ _)
  obtain ⟨Cr,hCr,hL⟩ := hL u c hu (hu'.trans (min_le_left _ _)) hc hc' η hη hη1
  obtain ⟨Dmin,hDmin,hP⟩ := hP L r hr a η C₀ t₀ Cr b₁ ha hη hη1 hC₀ ht₀ hCr hb₁ ψ hψ frame hf
  refine ⟨Dmin,hDmin,fun ratio hratio => ?_⟩
  obtain ⟨smin,hsmin,hP⟩ := hP ratio hratio
  refine ⟨smin,hsmin,fun scale hscale => ?_⟩
  obtain ⟨rad,length,k,hrad,hlen,hk,hP⟩ := hP scale hscale
  obtain ⟨N,δ,window,Hp,hδ,hwin,hHp,hP⟩ := hP k le_rfl
  obtain ⟨Cl,Hl,hCl,hHl,hL⟩ := hL Cr le_rfl window (by linarith) k hk
  have h1D : 1 ≤ ratio := hDmin.trans hratio
  have h1s : 1 ≤ scale := hsmin.trans hscale
  have h1Ds : 1 ≤ ratio*scale := by nlinarith
  obtain ⟨Ce,ae,hCe,hae,hreg⟩ := chain_regular r hr
  let ρ := Nat.ceil (rad*(L:ℝ)^k)
  have hlen' : 0 ≤ length*(1+k) := by positivity
  obtain ⟨Bb,hBb,hB⟩ := hB r.t ht Ce ae hCe hae ψ hψ ratio scale h1D h1s frame hf (η/1000) δ
    (length*(1+k)+1) (N+2) ρ (by linarith) hδ (by linarith)
  obtain ⟨Cb,Hb,hCb,hHb,hbias⟩ := bias_sum hC r hr u c hu (hu'.trans (min_le_right _ _)) hc
  obtain ⟨Ht,hHt,hT⟩ := hT L r hr
  obtain ⟨G,hG0,hstr⟩ := strength_step r hr
  obtain ⟨Hs,hHs,hS⟩ := hS 3 L le_rfl (le_trans (by norm_num) hr.2.1) hr.2.2.1 a (r.C₁+2) r.t.mesh
    (Nat.ceil (100000*(ratio*scale+1))+1) ha (by linarith)
    ht.2.2.2.2.2.2.2.2.2.2.2.2.1
  let N₁ : ℝ := ((2*ρ+1)^2 : ℕ)
  have hN₁ : 0 < N₁ := by simp only [N₁]; positivity
  refine ⟨k,Cl*Cl*Bb*N₁*((r.metricBound+1)+1)+Cl*Cb,
    max Hp (max Hl (max Hb (max Ht (max Hs (k*G))))),hk,by positivity,
    hHp.trans (le_max_left _ _),?_⟩
  intro H hH
  simp only [ge_iff_le,max_le_iff] at hH
  obtain ⟨H1,H2,H3,H4,H5,H6⟩ := hH
  obtain ⟨βp,hβp,hP⟩ := hP H H1
  obtain ⟨βl,hβl,hL⟩ := hL H H2
  obtain ⟨βs,hβs,hS⟩ := hS H H5
  refine ⟨max βp (max βl βs),hβp.trans (le_max_left _ _),?_⟩
  intro β R hβ hR hs D hD hDT K hK f hf1 hf2 i hki
  simp only [max_le_iff] at hβ
  obtain ⟨hβ1,hβ2,hβ3⟩ := hβ
  obtain ⟨hs',hside,hleg⟩ := hS β hβ3 R hR
  let j : Fin ((r.schedule H β R).J+1) := ⟨i.val-k,by have := i.isLt; omega⟩
  have hjJ : i.val-k < (r.schedule H β R).J := by have := i.isLt; omega
  let l₀ : Fin (r.schedule H β R).J := ⟨i.val-k,hjJ⟩
  let _ := (r.schedule H β R).levelNeZero hs false j
  have hsj : 100000*(ratio*scale+1) < ((r.schedule H β R).sideAt false j : ℝ) := by
    have h1 := hside false (i.val-k) hjJ.le
    have h2 : (Nat.ceil (100000*(ratio*scale+1)) : ℝ)+1 ≤
        ((r.schedule H β R).sideAt false j : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (100000*(ratio*scale+1))]
  have h3j : 3 ≤ (r.schedule H β R).sideAt false j := hs.2.2.2.2.2.2.2.2.1 false _ hjJ.le
  have hregj : IsRegularEnergy r.t.τ Ce ae ((D.laws false).U j) := hreg H β R hs D hD l₀
  have hcont : ContinuousOn ((D.laws false).U j) (chart r.t.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension hregj.1.continuousOn
  have hguard := (hD.2.2.2.2.1 false j).1
  have hbj : H ≤ D.b j.val := hD.2.2.2.1.2.2.1 _ hjJ.le
  have hbi : H ≤ D.b i.val := hD.2.2.2.1.2.2.1 _ (by have := i.isLt; omega)
  have hH1 : 1 ≤ H := hs.2.2.2.2.1
  obtain ⟨-,-,hZ,hprob,-⟩ := hG 3 _ le_rfl h3j r.t ht hguard.2.1 hguard.2.2 (D.b j.val)
    ((D.laws false).U j) (by linarith) hcont
  obtain ⟨F1,F2,F3,F4⟩ := hT H β R H4 hs D hD hDT K hK f hf1 hf2 j
  have hstr' := hstr H β R hs D hD k i.val (by have := i.isLt; omega)
  have hbij : D.b j.val ≤ 2*D.b i.val := by
    change D.b (i.val-k : ℕ) ≤ _
    linarith
  have hA1 : 0 < Cl*Real.exp (η*D.b i.val/16) := by positivity
  have key := disk_level hF D (fun l => hleg false l) K f i k b₁ hki η C₀ Cr t₀ window u c
    (Cl*Real.exp (η*D.b i.val/16)) (η/1000) δ (length*(1+k)) ratio scale
    (Bb*Real.exp (7*(η/1000)*D.b j.val)) (Real.exp (-4*Real.pi*D.b j.val)) ρ N ψ frame hA1
    (by positivity) (ENNReal.ofReal Cb) j rfl
    (hL β R hβ2 hR hs D hD hDT K hK f hf1 hf2 i (by omega)) ?_ ?_ ?_
    (self_testSquare h1Ds) ?_ ?_
  · refine key.trans ?_
    have hgr := gradient_term hA h3j hguard hmb hZ (hD.2.2.2.2.2.1 j) F3 F4
    have h7 := deep_numbers (η := η) (bi := D.b i.val) (bj := D.b j.val) hCl hBb hCb
      (by linarith : 0 < r.metricBound+1) hN₁ hη (by linarith) hbij hgr
      (J := ENNReal.ofReal (Real.exp (-4*Real.pi*D.b j.val)) *
        Jcost (r := r) D ψ ratio scale frame K f j)
      (F := ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
        (fun l => i.val-k ≤ l.val ∧ l.val < i.val),
          ENNReal.ofReal (Ucost D r.φ r.t r.Kvel u c K f l))
    have h8 : ENNReal.ofReal N₁ = (((2*ρ+1)^2 : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
    rw [h8] at h7
    exact h7
  · -- the paths
    intro o p q hpq
    have h1 := hP β R hβ1 hR hs D hD i hki o p q hpq
    rw [show η/1000/2 = η/2000 by ring]
    exact h1
  · -- the measurable carrier
    intro P faces hfaces
    exact hE _ r.t ht P faces _ hcont ψ hψ ratio scale h1D h1s hsj frame hf hfaces (η/1000) δ
      (length*(1+k)) N (by linarith) hδ hlen'
  · -- the product balls
    intro o faces hfaces pair μ P hp1 hp2 hpS
    have h1 := hB _ h3j hsj (D.b j.val) _ (by linarith) hregj hZ hprob o faces hfaces pair hp1 hp2
      hpS (projected K f j) F1 F2 F3
    exact h1
  · -- measurability
    intro x
    have h1 := (F4.2 x ∅).aemeasurable
    have h2 := omitted_empty hguard (D.b j.val) ((D.laws false).U j)
    exact h1.mono_measure h2.ge
  · -- the biases
    intro l hl1 hl2
    obtain ⟨g1,-,g3,g4⟩ := hT H β R H4 hs D hD hDT K hK f hf1 hf2 l.castSucc
    exact hbias H β R hs H3 D hD hDT K f l g1 g3 g4

end SigmaModel.DelDiskChange
