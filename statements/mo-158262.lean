import Mathlib

/-!
# Null sets visited infinitely often by trajectories of the shift dynamical system

Source: https://mathoverflow.net/questions/158262
Credit: @KGH1113

Newman asks three existence questions about an ergodic flow of normalized
shifts. The three conjuncts are their affirmative forms. The author singles
out two-sided real Wiener measure as the main example.
-/

namespace OMA.S_mo_158262

open MeasureTheory

abbrev Path (G : Type*) [TopologicalSpace G] [Group G] :=
  {w : C(ℝ, G) // w 0 = 1}

/-- Recenter the path at time t by multiplying on the right. -/
def shift {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (t : ℝ) (w : Path G) : Path G :=
  ⟨⟨fun s ↦ w.val (s + t) * (w.val t)⁻¹,
    (w.val.continuous.comp (continuous_id.add continuous_const)).mul continuous_const⟩, by simp⟩

def visits {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Set (Path G)) : Set (Path G) :=
  {w | ∀ n : ℕ, ∃ t : ℝ, n ≤ t ∧ shift t w ∈ A}

/-- For an ergodic probability on based paths, ask for a null set visited
arbitrarily late by a non-null set of paths, almost every path, or every path. -/
theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [PolishSpace G]
    [IsTopologicalGroup G],
    letI := borel (Path G)
    ∀ (μ : Measure (Path G)) [IsProbabilityMeasure μ],
    (∀ t : ℝ, 0 ≤ t → MeasurePreserving (shift (G := G) t) μ μ) →
    (∀ B : Set (Path G), MeasurableSet B →
      (∀ t : ℝ, 0 ≤ t → (shift t ⁻¹' B) =ᵐ[μ] B) → μ B = 0 ∨ μ Bᶜ = 0) →
    (∃ A : Set (Path G), μ A = 0 ∧ μ (visits A) ≠ 0) ∧
    (∃ A : Set (Path G), μ A = 0 ∧ μ (visits A)ᶜ = 0) ∧
    (∃ A : Set (Path G), μ A = 0 ∧ visits A = Set.univ) := by
  sorry

end OMA.S_mo_158262

