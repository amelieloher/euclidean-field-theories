module

public import SigmaModel.Proofs.Exp.IntegralBase.Guard

/-! Choosing a smaller open graph chart for SelectionIntegralBase, L1487–L1491. -/

public section

namespace SigmaModel.IntegralBase

open Filter Set

theorem choose_guard {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (E : Finset (EdgeOf G)) (V : Config G n) (u : ℝ) (hu : 0 < u)
    (h : ∀ e ∈ E, ‖T.diff V e‖ < 4*u) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < (4*u)^2 ∧
      ∀ e ∈ E, ‖T.diff V e‖^2 < a := by
  classical
  have hex : ∃ a : ℝ, 0 < a ∧ a < (4*u)^2 ∧ ∀ e ∈ E, ‖T.diff V e‖^2 < a := by
    induction E using Finset.induction_on with
    | empty => exact ⟨(4*u)^2/2,by positivity,by nlinarith [sq_pos_of_pos hu],by simp⟩
    | insert e E he ih =>
      obtain ⟨a,ha,ha',hEa⟩ := ih (fun f hf => h f (Finset.mem_insert_of_mem hf))
      have hb : ‖T.diff V e‖^2 < (4*u)^2 :=
        (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr (h e (Finset.mem_insert_self _ _))
      let a' := max a ((‖T.diff V e‖^2+(4*u)^2)/2)
      refine ⟨a',ha.trans_le (le_max_left _ _),max_lt ha' (by linarith),fun f hf => ?_⟩
      rcases Finset.mem_insert.mp hf with rfl|hf
      · exact (show ‖T.diff V f‖^2 < (‖T.diff V f‖^2+(4*u)^2)/2 by linarith).trans_le
          (le_max_right _ _)
      · exact (hEa f hf).trans_le (le_max_left _ _)
  obtain ⟨a,ha,ha',hE⟩ := hex
  exact ⟨a,(a+(4*u)^2)/2,ha,by linarith,by linarith,hE⟩

theorem graph_short_germ {G : Type} [AddCommGroup G] {n j : ℕ} (T : Periods G)
    (E : Finset (EdgeOf G)) (V : Config G n) (A : Fin j → G → Skew n)
    (a : ℝ) (h : ∀ e ∈ E, ‖T.diff V e‖^2 < a) :
    ∀ᶠ z in nhds 0, ∀ e ∈ E, ‖T.diff (rotateSpins A z V) e‖^2 < a := by
  apply (eventually_all_finset E).mpr
  intro e he
  have hs (x : G) : Continuous (fun z => (rotateSpins A z V x : Amb n)) := by
    rw [show (fun z => (rotateSpins A z V x : Amb n)) =
      ObsJets.rotated 1 (V x) (ObsJets.parameterGenerator (fun i => A i x) 1) from by
        funext z
        simp [ObsJets.rotateSpins_ambient,ObsJets.rotated,ObsJets.parameterGenerator_apply]]
    exact (ObsJets.rotated_smooth (r := (⊤ : ℕ∞)) _ _ _).continuous
  have hc : Continuous (fun z => ‖T.diff (rotateSpins A z V) e‖^2) :=
    ((hs _).sub (hs _)).norm.pow 2
  apply hc.continuousAt.eventually_lt continuousAt_const
  simpa only [rotate_zero] using h e he

end SigmaModel.IntegralBase

