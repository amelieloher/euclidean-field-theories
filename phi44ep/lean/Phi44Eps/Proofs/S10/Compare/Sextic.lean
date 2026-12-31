module

public import Phi44Eps.Proofs.S10.Compare.Pair
import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.S10.Calculus.JoinForm
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# The differences of the forcing of `E₆`, of `β` and of the error `e`

Paper `paper/phi44eps.tex`, lines 3730–3746. The joins of `μ₂` with itself, without their leading terms, are joins with one factor `E₄`:
`𝒥(μ₂,μ₂) - 36 g² 𝒥(Π,Π) = 𝒥(E₄,μ₂) + 6g 𝒥(Π,E₄)`. So the forcing of `E₆` has the degree two.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps KernelNorm

variable {ι : Type*} {C : ℝ≥0∞} {e s N : ι → ℝ≥0∞} {a b t : ι → ℝ} {L L' : ι → LateData} {i k r m : ℕ}

private theorem join_smul_left {n p q : ℕ} (B : Finset (Fin n)) (c : ℝ) (μ : SignedMeasure (Fin p → Space)) (ρ : SignedMeasure (Fin q → Space)) : join B (c • μ) ρ = c • join B μ ρ := by
  have := isFiniteMeasure_heatLaw
  refine ext_integral fun f hf hB => ?_
  have hs : StronglyMeasurable fun p : ((Fin p → Space) × (Fin q → Space)) × Space => f (joinPoints B p.1.1 p.1.2 p.2) := (hf.comp (measurable_joinPoints B)).stronglyMeasurable
  have h1 := hs.integral_prod_right' (ν := heatLaw) |>.measurable
  have h2 (z : (Fin p → Space) × (Fin q → Space)) : |∫ v, f (joinPoints B z.1 z.2 v) ∂heatLaw| ≤ 1 * heatLaw.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun v => hB _)
  simp only [join]
  rw [integral_join _ _ _ _ hf hB, integral_prod_bdd _ _ h1 h2]
  refine (VectorMeasure.integral_smul_vectorMeasure _ _).trans (Eq.trans ?_ (VectorMeasure.integral_smul_vectorMeasure _ _).symm)
  rw [integral_join _ _ _ _ hf hB, integral_prod_bdd _ _ h1 h2]

private theorem join_smul_right {n p q : ℕ} (B : Finset (Fin n)) (c : ℝ) (μ : SignedMeasure (Fin p → Space)) (ρ : SignedMeasure (Fin q → Space)) : join B μ (c • ρ) = c • join B μ ρ := by
  have := isFiniteMeasure_heatLaw
  refine ext_integral fun f hf hB => ?_
  have hs : StronglyMeasurable fun p : ((Fin p → Space) × (Fin q → Space)) × Space => f (joinPoints B p.1.1 p.1.2 p.2) := (hf.comp (measurable_joinPoints B)).stronglyMeasurable
  have h1 := hs.integral_prod_right' (ν := heatLaw) |>.measurable
  have h2 (z : (Fin p → Space) × (Fin q → Space)) : |∫ v, f (joinPoints B z.1 z.2 v) ∂heatLaw| ≤ 1 * heatLaw.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun v => hB _)
  simp only [join]
  rw [integral_join _ _ _ _ hf hB, integral_prod_symm_bdd _ _ h1 h2]
  refine (VectorMeasure.integral_smul_vectorMeasure _ _).trans (Eq.trans ?_ (VectorMeasure.integral_smul_vectorMeasure _ _).symm)
  rw [integral_join _ _ _ _ hf hB, integral_prod_symm_bdd _ _ h1 h2]

/-- The joins without their leading terms. -/
private theorem join_split {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) (L : LateData) (h : configNorm (L.E4 - (L.M2 - (6 * L.g) • quarticT L.P)) = 0) :
    configNorm ((join B L.M2 L.M2 - (36 * L.g ^ 2) • join B (quarticT L.P) (quarticT L.P)) - (join B L.E4 L.M2 + (6 * L.g) • join B (quarticT L.P) L.E4)) = 0 := by
  obtain ⟨h1, h2⟩ := IsPair.split_nonempty hB
  have h3 : #B = 3 := by simpa [tripleSplits] using (mem_filter.1 hB).2.1
  have h4 : #Bᶜ = 3 := by rw [card_compl, h3]; rfl
  obtain ⟨D, -, hD⟩ := exists_join_sub 6
  have hj (μ ν : SignedMeasure (Fin 4 → Space)) : configNorm (join B μ ν) ≤ D * (configNorm μ * configNorm ν) := (hD B h1 h2 4 4 (by omega) (by omega) μ μ ν ν).1
  set T := quarticT L.P with hT
  set Z := L.M2 - (L.E4 + (6 * L.g) • T) with hZ
  have hZ0 : configNorm Z = 0 := by
    rw [← configNorm_neg, ← h]
    congr 1
    rw [hZ]
    abel
  have e1 : (join B L.M2 L.M2 - (36 * L.g ^ 2) • join B T T) - (join B L.E4 L.M2 + (6 * L.g) • join B T L.E4) = join B Z L.M2 + (6 * L.g) • join B T Z := by
    have e2 : join B Z L.M2 = join B L.M2 L.M2 - join B L.E4 L.M2 - (6 * L.g) • join B T L.M2 := by
      rw [← join_smul_left, join_sub_left, join_sub_left, hZ, sub_sub]
    have e3 : join B T Z = join B T L.M2 - join B T L.E4 - (6 * L.g) • join B T T := by
      rw [← join_smul_right, join_sub_right, join_sub_right, hZ, sub_sub]
    rw [e2, e3]
    refine VectorMeasure.ext fun s _ => ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [e1]
  refine le_antisymm ((configNorm_add_le (by norm_num) _ _).trans ((add_le_add (hj _ _) ((configNorm_smul_le _ _).trans (mul_le_mul' le_rfl (hj _ _)))).trans_eq ?_)) zero_le
  rw [hZ0]
  ring

namespace IsPair

theorem close_joins (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P)
    (hM2 : CloseConfig e N 1 0 (fun j => (L j).M2) fun j => (L' j).M2) (hE : CloseConfig e N 2 1 (fun j => (L j).E4) fun j => (L' j).E4) {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) :
    CloseConfig e N 2 2 (fun j => join B (L j).M2 (L j).M2 - (36 * (L j).g ^ 2) • join B (quarticT (L j).P) (quarticT (L j).P))
      fun j => join B (L' j).M2 (L' j).M2 - (36 * (L' j).g ^ 2) • join B (quarticT (L' j).P) (quarticT (L' j).P) := by
  obtain ⟨h1, h2⟩ := split_nonempty hB
  have h3 : #B = 3 := by simpa [tripleSplits] using (mem_filter.1 hB).2.1
  have h4 : #Bᶜ = 3 := by rw [card_compl, h3]; rfl
  have c1 := hE.join h.e_le h1 h2 (by omega) (by omega) hM2 (n := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num)
  have c3 : CloseConfig e N 2 2 (fun j => (6 * (L j).g) • join B (quarticT (L j).P) (L j).E4) fun j => (6 * (L' j).g) • join B (quarticT (L' j).P) (L' j).E4 := by
    refine CloseConfig.smul (i := 1) (k := 0) (i' := 2) (k' := 1) h.e_le (by norm_num) (h.close_const_mul 6 (h.close_g hM2)) ?_ (by norm_num) (by norm_num) (by norm_num)
    exact ((h.close_quarticT hP).join h.e_le h1 h2 (by omega) (by omega) hE (n := 2) (r := 1) (by norm_num) (by norm_num) (by norm_num)).mono h.e_le le_rfl le_rfl
  refine h.config_near hs (by norm_num) (c1.add (by norm_num) c3) le_rfl le_rfl (fun j => ?_) fun j => ?_
  · rw [join_split hB _ (h.fst j).E4_eq]; exact zero_le
  · rw [join_split hB _ (h.snd j).E4_eq]; exact zero_le

theorem close_F6 (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P)
    (hM2 : CloseConfig e N 1 0 (fun j => (L j).M2) fun j => (L' j).M2) (hM3 : CloseConfig e N 2 1 (fun j => (L j).M3) fun j => (L' j).M3)
    (hM4 : CloseConfig e N 3 2 (fun j => (L j).M4) fun j => (L' j).M4) (hE : CloseConfig e N 2 1 (fun j => (L j).E4) fun j => (L' j).E4) :
    CloseConfig e N 2 2 (fun j => (L j).F6) fun j => (L' j).F6 := by
  have hg := h.close_g hM2
  have hη := h.close_eta hs hy hP (by norm_num) hM2
  have hgg : CloseNum e N 2 1 (fun j => (L j).g ^ 2) fun j => (L' j).g ^ 2 := (hg.mul h.e_le hg (by norm_num) (by norm_num) (by norm_num)).congr (fun j => sq _) fun j => sq _
  have hc : CloseNum e N 2 2 (fun j => (L j).g ^ 2 * (L j).rho - 2 * ((L j).g * (L j).tau)) fun j => (L' j).g ^ 2 * (L' j).rho - 2 * ((L' j).g * (L' j).tau) := by
    have c1 := hgg.mul h.e_le (h.close_rho hs hy (by norm_num) hM2) (n := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num)
    have c2 := h.close_const_mul (-2) (hg.mul h.e_le (h.close_tau hs hy (by norm_num) hM3) (n := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num))
    exact (c1.add c2).congr (fun j => by ring) fun j => by ring
  refine h.config_near hs (by norm_num) (i := 2) (k := 2) (ν := fun j => (L j).sexticModel (a j)) (ν' := fun j => (L' j).sexticModel (a j)) ?_ le_rfl le_rfl
    (fun j => (h.fst j).F6_eq) fun j => (h.snd j).F6_eq
  refine CloseConfig.sub (by norm_num) ?_ ?_
  · refine CloseConfig.smul h.e_le (by norm_num) (h.close_ayx hy) (CloseConfig.sub (by norm_num) (CloseConfig.sum (by norm_num) _ fun B hB => h.close_joins hs hP hM2 hE hB) ?_)
      (i' := 2) (k' := 2) (n := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num)
    have hc4 := CloseConfig.mono h.e_le (hM4.contact (by norm_num)) (n := 2) (r := 2) (by norm_num) le_rfl
    exact CloseConfig.smul (i := 0) (k := 2) (i' := 2) (k' := 2) h.e_le (by norm_num) (close_const (1 / 2) 2) hc4 (by norm_num) (by norm_num) (by norm_num)
  · refine CloseConfig.smul h.e_le (by norm_num) (h.close_const_mul 36 (h.close_x hy)) (CloseConfig.sum (by norm_num) _ fun B hB => ?_) (i' := 2) (k' := 2) (n := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num)
    refine CloseConfig.add (by norm_num) ?_ ?_
    · exact (h.close_sexticD hP (by norm_num) hη hB).smul h.e_le (by norm_num) hgg (by norm_num) (by norm_num) (by norm_num)
    · exact (h.close_sexticT hP hB).smul h.e_le (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)

theorem close_beta (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) :
    CloseNum e N 0 0 (fun j => (L j).beta) fun j => (L' j).beta := by
  have ht := CloseConfig.tree h.e_le (by norm_num) (fun _ : Fin 3 => ({2} : Finset (Fin 3))) (fun _ => singleton_nonempty _) (η := fun _ j => (L j).P) (η' := fun _ j => (L' j).P)
    (a := fun _ => 0) (d := fun _ => 0) (n := 0) (r := 0) (fun _ => hP) (by simp) fun x => by omega
  have hl : CloseNum e N 0 0 (fun j => loop3 (L j).P) fun j => loop3 (L' j).P := (CloseConfig.contact (m := 1) le_rfl ht).mass le_rfl
  exact h.num_near hs (((h.close_const_mul 18 (h.close_ayxx hy)).mul h.e_le hl (n := 0) (r := 0) (by norm_num) (by norm_num) (by norm_num)).congr
    (v := fun j => 18 * a j * (L j).y * (L j).x ^ 2 * loop3 (L j).P) (v' := fun j => 18 * a j * (L' j).y * (L' j).x ^ 2 * loop3 (L' j).P) (fun j => by ring) fun j => by ring)
    (by norm_num) (by norm_num) (fun j => (h.fst j).beta_eq) fun j => (h.snd j).beta_eq

theorem close_er (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y)
    (hM2 : CloseConfig e N 1 0 (fun j => (L j).M2) fun j => (L' j).M2) (hE : CloseConfig e N 2 1 (fun j => (L j).E4) fun j => (L' j).E4)
    (hE6 : CloseConfig e N 2 2 (fun j => (L j).E6) fun j => (L' j).E6) : CloseNum e N 2 2 (fun j => (L j).er) fun j => (L' j).er := by
  have c1 := (h.close_const_mul 2 ((h.close_ayxx hy).mul h.e_le (h.close_g hM2) (n := 1) (r := 0) (by norm_num) (by norm_num) (by norm_num))).mul h.e_le
    ((hE.contact (by norm_num)).mass (by norm_num)) (n := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num)
  have c2 := (h.close_const_mul (-(1 / 12)) (h.close_ayx hy)).mul h.e_le ((hE6.contact (by norm_num)).mass (by norm_num)) (n := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num)
  exact h.num_near hs ((c1.add c2).congr
    (v := fun j => 2 * a j * (L j).y * (L j).x ^ 2 * (L j).g * contact (L j).E4 Set.univ - a j * (L j).y * (L j).x / 12 * contact (L j).E6 Set.univ)
    (v' := fun j => 2 * a j * (L' j).y * (L' j).x ^ 2 * (L' j).g * contact (L' j).E4 Set.univ - a j * (L' j).y * (L' j).x / 12 * contact (L' j).E6 Set.univ)
    (fun j => by ring) fun j => by ring) le_rfl le_rfl (fun j => (h.fst j).er_eq) fun j => (h.snd j).er_eq

end IsPair

end Phi44Eps.Proofs.Compare
