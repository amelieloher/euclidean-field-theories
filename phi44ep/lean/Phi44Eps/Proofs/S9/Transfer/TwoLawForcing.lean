module

public import Phi44Eps.Proofs.S9.Transfer.TwoLawKernel
public import Phi44Eps.Proofs.S9.Transfer.Limit
public import Phi44Eps.Proofs.S9.Transfer.PushSystem
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.Transfer.OneLawControl
import Phi44Eps.Proofs.S9.Transfer.Situations

/-!
# The forcing in situation (a)

`flowRhs i r` is `(r ∂_r) W_r^{(i)}` as a function of the source of the `i`-th law; it is a controlled family (`flowRhs_control`). After the cancellations the difference of the forcings of the two laws is the forcing in the statement of e.src.transfer (`forcing_sub`).
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Transfer

open PathPosed hiding lawSource

variable {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {a b : ℝ} {C : Fin 2 → ℝ} {Cl cl : Fin 2 → ℕ → ℝ}

/-- `r ∂_r W_r^{(i)}` by the flow equation. -/
@[expose] noncomputable def flowRhs (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (i : Fin 2) (r : ℝ) : SourceJet := fun l h q =>
  jetTrace (flowKernel ε (N i * r)) (lawJet ε N g lam i r) l h q / 2 + jetDrift (flowKernel ε (N i * r)) (lawJet ε N g lam i r) (lawJet ε N g lam i r) l h q / 2

section
variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hN : ∀ i, 1 ≤ N i) (haN : ∀ i, 1 ≤ N i * a) (HL : ∀ i, LawBounds ε (g i) (lam i) (C i) (Cl i) (cl i) (Set.Icc (N i * a) (N i * b)))
include hε hN haN HL

theorem flowRhs_control (hab : a ≤ b) {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) (i : Fin 2) {l : ℕ} (hl : 1 ≤ l) : Control (cutSeq ψ) (Set.Icc a b) (flowRhs ε N g lam i) l (4 * l) 2 := by
  have h0 := one_pos.trans_le (hN i)
  have hc (n : ℕ) (hn : 1 ≤ n) (M : ℕ) : Control (cutSeq ψ) (Set.Icc a b) (lawJet ε N g lam i) n M 1 := control_logZ hε (HL i) h0 (haN i) hψ hn M
  obtain ⟨κ, hκ, hQ⟩ := exists_flowKernel_decay ε (one_pos.trans_le (haN i)) (mul_le_mul_of_nonneg_left hab h0.le) (1 + 1 + 4 * l + 4)
  have hQ' (r : ℝ) (hr : r ∈ Set.Icc a b) := hQ (N i * r) ⟨mul_le_mul_of_nonneg_left hr.1 h0.le, mul_le_mul_of_nonneg_left hr.2 h0.le⟩
  have h1 : Control (cutSeq ψ) (Set.Icc a b) (fun r => jetTrace (flowKernel ε (N i * r)) (lawJet ε N g lam i r)) l (4 * l) 2 := by
    refine (Control.wTrace (N := 4 * l) (isCutSeq hψ) (hc (l + 1 + 1) (by omega) (4 * l + 8)) hl (K := fun r p => flowKernel ε (N i * r) (p.1 - p.2)) (κ := κ) fun r hr p => ?_).mono le_rfl (by norm_num)
    exact (hQ' r hr _).trans (mul_le_of_le_one_right hκ (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight _))))
  have h2 : Control (cutSeq ψ) (Set.Icc a b) (fun r => jetDrift (flowKernel ε (N i * r)) (lawJet ε N g lam i r) (lawJet ε N g lam i r)) l (4 * l) 2 :=
    Control.drift (N := 4 * l) (u := 1) (p := 1) (isCutSeq hψ) (fun m _ => hc (m + 1) (by omega) (1 + 4 * l + 4)) (fun m _ => hc (m + 1) (by omega) (1 + 4 * l + 4)) le_rfl le_rfl hQ' hl
  have h3 := (h1.add h2).smul (c := fun _ => 1 / 2) (c₀ := 1 / 2) fun r _ => by norm_num
  have e : flowRhs ε N g lam i = fun r l h q => 1 / 2 * (jetTrace (flowKernel ε (N i * r)) (lawJet ε N g lam i r) l h q + jetDrift (flowKernel ε (N i * r)) (lawJet ε N g lam i r) (lawJet ε N g lam i r) l h q) := by
    funext r l h q
    rw [flowRhs]
    ring
  rw [e]
  exact h3

theorem lawJet_isSourceJet (i : Fin 2) {r : ℝ} (hr : r ∈ Set.Icc a b) : IsSourceJet (lawJet ε N g lam i r) := by
  have h0 := one_pos.trans_le (hN i)
  have hm : N i * r ∈ Set.Icc (N i * a) (N i * b) := ⟨mul_le_mul_of_nonneg_left hr.1 h0.le, mul_le_mul_of_nonneg_left hr.2 h0.le⟩
  exact (logZIsLocalJet ε hε (g i) (lam i) _ (HL i).param (one_pos.trans_le ((haN i).trans hm.1)) ((HL i).chi _ hm)).2.1

variable {r : ℝ} (hr : r ∈ Set.Icc a b) {l : ℕ} (hl : 1 ≤ l) {U : Space → ℝ} {v : Fin l → Space → ℝ} (hU : ∀ i, IsSource (lawSource ε N O i U)) (hv : ∀ i j, Fast (lawSource ε N O i (v j)))
include hr hl hU hv

theorem lawPair : LawPair (fun i => lawJet ε N g lam i r) (fun i => lawSource ε N O i U) (fun i j => lawSource ε N O i (v j)) (latticeKernel ε N O r) := by
  have ha : 0 < a := pos_of_mul_pos_right (one_pos.trans_le (haN 0)) (zero_le_one.trans (hN 0))
  refine ⟨hl, fun i => ⟨fun m hm M => ?_, hU i, hv i⟩, fun i i' => latticeKernel_rapid hN ha hr i i', latticeKernel_symm r⟩
  have h0 := one_pos.trans_le (hN i)
  obtain ⟨C', hC'⟩ := (HL i).jetBound hε (b := N i * b) (Set.Icc_subset_Icc_left (haN i)) hm M
  exact ⟨C', hC' _ ⟨mul_le_mul_of_nonneg_left hr.1 h0.le, mul_le_mul_of_nonneg_left hr.2 h0.le⟩⟩

omit hε hN haN HL hr hl hU hv in
/-- `Q ∂^{|I|+1}W̄(h)[v_I]` on the lattices. -/
theorem lawSource_push (i : Fin 2) (I : Finset (Fin l)) :
    lawSource ε N O i (twoLawPush ε N g lam O r U v I) = pairPush (fun i => lawJet ε N g lam i r) (fun i => lawSource ε N O i U) (fun i j => lawSource ε N O i (v j)) (latticeKernel ε N O r) i I := by
  funext z
  change N i ^ (-((3 + alphaExp ε) / 2)) * (_ / 2) = _
  rw [pairPush, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [applyKernel, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [latticeKernel, partialGrad]
  ring

/-- **The forcing of the difference.** -/
theorem forcing_sub (hab : a ≤ b) (hUg : Grows (posWeight (twoLawBackwardSystem ε N g lam O)) U) (hvg : ∀ j, Grows (decayWeight (twoLawBackwardSystem ε N g lam O) 10) (v j)) :
    (∀ i : Fin 2, Summable (jetTerm (lawJet ε N g lam i r) (lawSource ε N O i U) fun j => lawSource ε N O i (v j)) ∧ Summable (jetTerm (errorJet ε N g lam i r) (lawSource ε N O i U) fun j => lawSource ε N O i (v j)) ∧
      ∀ I : Finset (Fin l), 2 ≤ I.card →
        (∀ y, Summable (jetTerm (lawJet ε N g lam i r) (lawSource ε N O i U) (subfamilySnoc (fun j => lawSource ε N O i (v j)) I (Pi.single y 1)))) ∧
        (∀ x, Summable fun y : Site => cutDensity ε r (x - O i (scaledSite (N i) y)) * jetSeries (lawJet ε N g lam i r) (lawSource ε N O i U) (subfamilySnoc (fun j => lawSource ε N O i (v j)) I (Pi.single y 1))) ∧
        Summable (jetTerm (lawJet ε N g lam i r) (lawSource ε N O i U) (subfamilySnoc (fun j => lawSource ε N O i (v j)) Iᶜ (lawSource ε N O i (twoLawPush ε N g lam O r U v I))))) ∧
    fullForcing (ownKernel ε N 0) (lawJet ε N g lam 0) (flowRhs ε N g lam 0) r (lawSource ε N O 0 U) (lawSource ε N O 0 ((twoLawBackwardSystem ε N g lam O).drift r U)) (fun j => lawSource ε N O 0 (v j))
        (fun j => lawSource ε N O 0 ((twoLawBackwardSystem ε N g lam O).response r U (v j))) -
      fullForcing (ownKernel ε N 1) (lawJet ε N g lam 1) (flowRhs ε N g lam 1) r (lawSource ε N O 1 U) (lawSource ε N O 1 ((twoLawBackwardSystem ε N g lam O).drift r U)) (fun j => lawSource ε N O 1 (v j))
        (fun j => lawSource ε N O 1 ((twoLawBackwardSystem ε N g lam O).response r U (v j))) =
      twoLawForcing ε N g lam O r U v + twoLawErrorValue ε N g lam O r U v := by
  have ha : 0 < a := pos_of_mul_pos_right (one_pos.trans_le (haN 0)) (zero_le_one.trans (hN 0))
  have H := lawPair (O := O) hε hN haN HL hr hl hU hv
  have hE (i : Fin 2) := kernelError_fast (ε := ε) hN ha hr i
  have hQ (i : Fin 2) := ownKernel_fast (ε := ε) hN ha hr i
  have hflow (i : Fin 2) := (H.rapid i).flow_eq hl (hE i) (kernelError_neg i r) (hQ i) (ownKernel_neg i r)
  refine ⟨fun i => ⟨(H.rapid i).summable_all hl, (hflow i).1, fun I _ => ⟨fun y => (H.rapid i).summable I (.inl (fast_single y)), fun x => summable_fast_mul (point_fast hN ha hr i x) ((H.rapid i).grad_tempered I), ?_⟩⟩, ?_⟩
  · rw [lawSource_push]
    exact H.summable_push i I
  obtain ⟨s, C₀, qb, G, HS⟩ := exists_isLawSystem_two hε ha hab (fun i => one_pos.trans_le (hN i)) haN O HL
  have hq (x : Space) (i : Fin 2) (I : Finset (Fin l)) : ∑' z, cutDensity ε r (x - O i (scaledSite (N i) z)) / 2 * (N i ^ (-((3 + alphaExp ε) / 2)) * jetSeries (lawJet ε N g lam i r) (lawSource ε N O i U) (subfamilySnoc (fun j => lawSource ε N O i (v j)) I (Pi.single z 1))) =
      (∑' z, cutDensity ε r (x - O i (scaledSite (N i) z)) * (N i ^ (-((3 + alphaExp ε) / 2)) * jetSeries (lawJet ε N g lam i r) (lawSource ε N O i U) (subfamilySnoc (fun j => lawSource ε N O i (v j)) I (Pi.single z 1)))) / 2 := by
    rw [← tsum_div_const]
    exact tsum_congr fun z => by ring
  have hd : (twoLawBackwardSystem ε N g lam O).drift r U = twoLawPush ε N g lam O r U v ∅ := by
    funext x
    refine (HS.drift_push hr hUg (fun i j => lawSource ε N O i (v j)) x).trans ?_
    rw [twoLawPush, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => hq x i ∅
  have hρ (j : Fin l) : (twoLawBackwardSystem ε N g lam O).response r U (v j) = twoLawPush ε N g lam O r U v {j} := by
    funext x
    refine (HS.response_push hr hUg (hvg j) (fun i j => lawSource ε N O i (v j)) j (fun i => rfl) x).trans ?_
    rw [twoLawPush, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => hq x i {j}
  have hJ (i : Fin 2) := lawJet_isSourceJet hε hN haN HL i hr
  have hid := H.twoLaw_identity hE (fun i => kernelError_neg i r) hQ (fun i => ownKernel_neg i r) (fun i => latticeKernel_self hN r i) (fun i => isSymmAt_of_jet (hJ i) (by omega) (hU i)) (fun i => isSymmAt_of_jet (hJ i) hl (hU i))
    (J := fun i => fullForcing (ownKernel ε N i) (lawJet ε N g lam i) (flowRhs ε N g lam i) r (lawSource ε N O i U) (lawSource ε N O i ((twoLawBackwardSystem ε N g lam O).drift r U)) (fun j => lawSource ε N O i (v j))
        (fun j => lawSource ε N O i ((twoLawBackwardSystem ε N g lam O).response r U (v j)))) fun i => by
      have e : flowRhs ε N g lam i r = fun l h q => jetTrace (fun y => kernelError ε N i r y + ownKernel ε N i r y) (lawJet ε N g lam i r) l h q / 2 +
          jetDrift (fun y => kernelError ε N i r y + ownKernel ε N i r y) (lawJet ε N g lam i r) (lawJet ε N g lam i r) l h q / 2 := by
        rw [← flowKernel_split]
        rfl
      rw [fullForcing, e, hd]
      simp only [hρ, lawSource_push]
  refine hid.trans ?_
  rw [twoLawForcing, twoLawErrorValue]
  simp only [lawSource_push]
  rfl

end

end Phi44Eps.Proofs.Transfer
