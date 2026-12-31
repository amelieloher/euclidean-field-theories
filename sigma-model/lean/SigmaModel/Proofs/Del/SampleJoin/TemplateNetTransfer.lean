module

public import SigmaModel.Proofs.Del.SampleJoin.TemplateAssembly

/-!
# Common bounds over the finite net for DelSampleJoin

The reference of a template is the endpoint with larger continuum energy.
Taking common bounds over the finite net makes the thresholds independent
of the particular pair on the lattice, P2:L4491–4507 and P2:L4517–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set

noncomputable def templateReference (r : ℝ) (left right : JoinContField) : JoinContField :=
  if templateEnergy r left ≤ templateEnergy r right then right else left

theorem templateReference_cases (r : ℝ) (left right : JoinContField) :
    templateReference r left right = left ∨ templateReference r left right = right := by
  unfold templateReference
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem templateReference_energy (r : ℝ) (left right : JoinContField) :
    templateEnergy r (templateReference r left right) =
      max (templateEnergy r left) (templateEnergy r right) := by
  unfold templateReference
  split
  · rw [max_eq_right (by assumption)]
  · rw [max_eq_left (le_of_not_ge (by assumption))]

theorem uniform_template_net (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid) (hL : 1 ≤ L)
    {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {frame : Sph 3 → Sph 3} (hframe : Del.IsFrame frame)
    {r b e eps D s lstar G B : ℝ} (hr : lstar + 2 < r) (hl : 0 < lstar)
    (C : ProfileControls rules ψ frame b e eps D s)
    {net : Set (EndpointPair (pathRadius r) lstar G B)} (hnet : net.Finite)
    (hchain : ∀ u ∈ net, ∃ n : ℕ, JoinContChain ψ (10000 * (D + 1)) (bufferRadius r + 1)
      (Metric.ball 0 r) (max (templateEnergy r u.left) (templateEnergy r u.right) + e)
      n u.left u.right) :
    ∃ h₀ b₀ len : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ len ∧
      ∀ u ∈ net, TemplateRule rules ψ frame r b e eps D s h₀ b₀ len (Nat.ceil len)
        (templateReference r u.left u.right) u.left u.right := by
  let P (u : EndpointPair (pathRadius r) lstar G B) (h₀ b₀ len : ℝ) :=
    TemplateRule rules ψ frame r b e eps D s h₀ b₀ len (Nat.ceil len)
      (templateReference r u.left u.right) u.left u.right
  have hproc (u : EndpointPair (pathRadius r) lstar G B) (hu : u ∈ net) :
      ∃ h₀ b₀ K : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ K ∧
        ∀ h c len : ℝ, h ≤ h₀ → b₀ ≤ c → K ≤ len → P u h c len := by
    let ref := templateReference r u.left u.right
    have hcase : ref = u.left ∨ ref = u.right := templateReference_cases ..
    have hR : bufferRadius r + 1 ≤ pathRadius r := by
      unfold bufferRadius pathRadius blendRadius
      linarith
    have href : JoinContRegular (bufferRadius r + 1) ref := by
      rcases hcase with he | he
      · rw [he]; exact regular_restrict hR u.left_regular
      · rw [he]; exact regular_restrict hR u.right_regular
    have hsub : joinContDisk (lstar + 1) ⊆ Metric.ball (0 : E2) r :=
      Metric.closedBall_subset_ball (by linarith)
    have hex : EqOn ref u.left (Metric.ball (0 : E2) r)ᶜ := by
      rcases hcase with he | he
      · rw [he]; exact fun _ _ => rfl
      · rw [he]; exact u.exterior.symm.mono (compl_subset_compl.2 hsub)
    obtain ⟨n, hc⟩ := hchain u hu
    rw [← templateReference_energy] at hc
    obtain ⟨N, h₀, b₀, len, hh₀, hb₀, hlen, hT⟩ :=
      template_transfer increment hrules hL hψ hframe (show 1 ≤ r by linarith) C href hex hc
    refine ⟨h₀, b₀, max len N, hh₀, hb₀, hlen.trans (le_max_left _ _), ?_⟩
    intro h c ℓ hh hb hl k g J o δ W hanchor hg hs hδ hguard hseed hδs M hE
    obtain ⟨n', hn', hpath⟩ := hT k J W hanchor (hg.trans hh) (hb.trans hs) hδ hguard
      hseed hδs M hE
    have hc' : N ≤ Nat.ceil ℓ := by
      exact_mod_cast ((le_max_right len (N : ℝ)).trans hl).trans (Nat.le_ceil ℓ)
    refine ⟨n', hn'.trans hc', ?_⟩
    unfold SampleChain at hpath ⊢
    exact hpath.weaken (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hl) (by positivity))
      (fun _ h => h) (fun _ _ _ h => h)
  obtain ⟨h₀, b₀, len, hh₀, hb₀, hlen, h⟩ := finite_uniform_thresholds hnet P hproc
  exact ⟨h₀, b₀, len, hh₀, hb₀, hlen, fun u hu => h u hu h₀ b₀ len le_rfl le_rfl le_rfl⟩

end SigmaModel.DelSampleJoin
