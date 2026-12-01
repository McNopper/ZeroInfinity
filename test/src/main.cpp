#include <cstdint>
#include <cstdio>
#include <limits>
#include <algorithm>
#include <bit>
#include <random>

#include <gtest/gtest.h>

#include "IntervalNumber.hpp"

// Basic tests regarding numeric limits in C++.

TEST(Basics, ZeroByInfinity)
{
    double result = 0.0 * INF;

    EXPECT_EQ(true, std::isnan(result));
}

TEST(Basics, OnePlusInfinity)
{
    double result = 1.0 + INF;

    EXPECT_EQ(true, std::isinf(result));
}

TEST(Basics, MinusInfinityByInfinity)
{
    double result = -INF * INF;

    EXPECT_EQ(true, std::isinf(result));
}

TEST(Basics, InfinityMinusInfinity)
{
    double result = INF - INF;

    EXPECT_EQ(true, std::isnan(result));
}

// Tests for the interval number implementation.

TEST(IntervalNumber, ConstructorStandard01)
{
    IntervalNumber result{};

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 0.0);
}

TEST(IntervalNumber, ConstructorStandard02)
{
    IntervalNumber result{0.0, 10.0};

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 10.0);

    // The constructor orders its endpoints, as the pair notation of the formalization
    // does (Lean: `ofPair`).
    IntervalNumber reversed{10.0, 0.0};

    EXPECT_EQ(reversed.getX0(), 0.0);
    EXPECT_EQ(reversed.getX1(), 10.0);
    EXPECT_EQ(IntervalNumber(INF, -INF), IntervalNumber(-INF, INF));
}

TEST(IntervalNumber, ConstructorZeroInfinity)
{
    IntervalNumber result{0.0, INF};

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, ConstructorNaN01)
{
    IntervalNumber result{0.0, QUIET_NAN};

    EXPECT_EQ(true, std::isnan(result.getX0()));
    EXPECT_EQ(true, std::isnan(result.getX1()));
}

TEST(IntervalNumber, ConstructorNaN02)
{
    IntervalNumber result{QUIET_NAN, 0.0};

    EXPECT_EQ(true, std::isnan(result.getX0()));
    EXPECT_EQ(true, std::isnan(result.getX1()));
}

TEST(IntervalNumber, Multiplication01)
{
    IntervalNumber b{1.0};

    auto result = -1.0 * b;

    EXPECT_EQ(result.getX0(), -1.0);
    EXPECT_EQ(result.getX1(), -1.0);
}

TEST(IntervalNumber, Multiplication02)
{
    IntervalNumber b{INF};

    auto result = -1.0 * b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), -INF);
}

TEST(IntervalNumber, Multiplication03)
{
    IntervalNumber b{0.0, INF};

    auto result = -1.0 * b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), 0.0);
}

TEST(IntervalNumber, Multiplication04)
{
    IntervalNumber a{2.0};
    IntervalNumber b{3.0};

    auto result = a * b;

    EXPECT_EQ(result.getX0(), 6.0);
    EXPECT_EQ(result.getX1(), 6.0);
}

TEST(IntervalNumber, Multiplication05)
{
    IntervalNumber a{0.0, INF};
    IntervalNumber b{0.0, INF};

    auto result = a * b;

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, RuleI_ZeroTimesInfinity)
{
    // Rule I: 0 * ∞ = [0, ∞]in
    IntervalNumber a{0.0};
    IntervalNumber b{INF};

    auto result = a * b;

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, RuleII_ZeroTimesNegativeInfinity)
{
    // Rule II: 0 * -∞ = [-∞, 0]in
    IntervalNumber a{0.0};
    IntervalNumber b{-INF};

    auto result = a * b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), 0.0);
}

TEST(IntervalNumber, Thesis01)
{
    IntervalNumber a{-1.0};
    IntervalNumber bc{-INF, 0.0};

    auto result = a * bc;

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Thesis02)
{
    IntervalNumber a{-1.0};
    IntervalNumber b{0.0};
    IntervalNumber c{-INF};

    auto result = a * (b * c);

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, MultiplicationNotAssociative)
{
    IntervalNumber a{-1.0};
    IntervalNumber b{0.0};
    IntervalNumber c{-INF};

    auto result_0 = a * (b * c);
    auto result_1 = (a * b) * c;

    EXPECT_NE(result_0, result_1);
}

// Additional tests for complete interval multiplication.

TEST(IntervalNumber, MultiplicationNegativeIntervals)
{
    IntervalNumber a{-2.0, -1.0};
    IntervalNumber b{3.0, 4.0};

    auto result = a * b;

    EXPECT_EQ(result.getX0(), -8.0);
    EXPECT_EQ(result.getX1(), -3.0);
}

TEST(IntervalNumber, MultiplicationMixedSigns)
{
    IntervalNumber a{-2.0, 3.0};
    IntervalNumber b{-1.0, 4.0};

    auto result = a * b;

    EXPECT_EQ(result.getX0(), -8.0);
    EXPECT_EQ(result.getX1(), 12.0);
}

TEST(IntervalNumber, MultiplicationSpanningZero)
{
    IntervalNumber a{-3.0, 2.0};
    IntervalNumber b{-1.0, 1.0};

    auto result = a * b;

    EXPECT_EQ(result.getX0(), -3.0);
    EXPECT_EQ(result.getX1(), 3.0);
}

TEST(IntervalNumber, MultiplicationWithInfinityEndpoints)
{
    IntervalNumber a{-INF, -1.0};
    IntervalNumber b{2.0, 3.0};

    auto result = a * b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), -2.0);
}

// Addition tests

TEST(IntervalNumber, Addition01)
{
    IntervalNumber a{1.0, 2.0};
    IntervalNumber b{3.0, 4.0};

    auto result = a + b;

    EXPECT_EQ(result.getX0(), 4.0);
    EXPECT_EQ(result.getX1(), 6.0);
}

TEST(IntervalNumber, Addition02)
{
    IntervalNumber a{-2.0, 3.0};
    IntervalNumber b{-1.0, 5.0};

    auto result = a + b;

    EXPECT_EQ(result.getX0(), -3.0);
    EXPECT_EQ(result.getX1(), 8.0);
}

TEST(IntervalNumber, AdditionInfinity)
{
    IntervalNumber a{0.0, INF};
    IntervalNumber b{INF};

    auto result = a + b;

    EXPECT_EQ(result.getX0(), INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, AdditionIndeterminateForm)
{
    // ∞ + -∞ = [-∞, ∞]in
    IntervalNumber a{INF};
    IntervalNumber b{-INF};

    auto result = a + b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, AdditionIndeterminateFormReverse)
{
    // -∞ + ∞ = [-∞, ∞]in
    IntervalNumber a{-INF};
    IntervalNumber b{INF};

    auto result = a + b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

// Subtraction tests

TEST(IntervalNumber, Subtraction01)
{
    IntervalNumber a{5.0, 8.0};
    IntervalNumber b{2.0, 3.0};

    auto result = a - b;

    EXPECT_EQ(result.getX0(), 2.0);
    EXPECT_EQ(result.getX1(), 6.0);
}

TEST(IntervalNumber, Subtraction02)
{
    IntervalNumber a{-2.0, 3.0};
    IntervalNumber b{-5.0, 1.0};

    auto result = a - b;

    EXPECT_EQ(result.getX0(), -3.0);
    EXPECT_EQ(result.getX1(), 8.0);
}

TEST(IntervalNumber, SubtractionIndeterminateForm)
{
    // ∞ - ∞ = [-∞, ∞]in
    IntervalNumber a{INF};
    IntervalNumber b{INF};

    auto result = a - b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, SubtractionMinusInfinity)
{
    // -∞ - (-∞) = [-∞, ∞]in
    IntervalNumber a{-INF};
    IntervalNumber b{-INF};

    auto result = a - b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

// Division tests

TEST(IntervalNumber, Division01)
{
    IntervalNumber a{6.0, 12.0};
    IntervalNumber b{2.0, 3.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), 2.0);
    EXPECT_EQ(result.getX1(), 6.0);
}

TEST(IntervalNumber, Division02)
{
    IntervalNumber a{-8.0, 4.0};
    IntervalNumber b{2.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), -4.0);
    EXPECT_EQ(result.getX1(), 2.0);
}

TEST(IntervalNumber, DivisionByZeroIndeterminateForm)
{
    // 0/0 = [-∞, ∞]in
    IntervalNumber a{0.0};
    IntervalNumber b{0.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, DivisionInfinityByInfinity)
{
    // ∞/∞ = [0, ∞]in
    IntervalNumber a{INF};
    IntervalNumber b{INF};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, DivisionByInfinity)
{
    IntervalNumber a{5.0, 10.0};
    IntervalNumber b{INF};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 0.0);
}

TEST(IntervalNumber, DivisionNegativeIntervals)
{
    IntervalNumber a{-12.0, -6.0};
    IntervalNumber b{2.0, 3.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), -6.0);
    EXPECT_EQ(result.getX1(), -2.0);
}

// Absolute value tests

TEST(IntervalNumber, AbsoluteValue01)
{
    IntervalNumber a{3.0, 5.0};

    auto result = abs(a);

    EXPECT_EQ(result.getX0(), 3.0);
    EXPECT_EQ(result.getX1(), 5.0);
}

TEST(IntervalNumber, AbsoluteValue02)
{
    IntervalNumber a{-5.0, -3.0};

    auto result = abs(a);

    EXPECT_EQ(result.getX0(), 3.0);
    EXPECT_EQ(result.getX1(), 5.0);
}

TEST(IntervalNumber, AbsoluteValue03)
{
    // Interval contains zero
    IntervalNumber a{-5.0, 3.0};

    auto result = abs(a);

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 5.0);
}

TEST(IntervalNumber, AbsoluteValue04)
{
    IntervalNumber a{-10.0, 15.0};

    auto result = abs(a);

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 15.0);
}

TEST(IntervalNumber, AbsoluteValueZero)
{
    IntervalNumber a{0.0};

    auto result = abs(a);

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 0.0);
}

TEST(IntervalNumber, AbsoluteValueInfinity)
{
    IntervalNumber a{-INF, INF};

    auto result = abs(a);

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, AbsoluteValueNegativeInfinity)
{
    IntervalNumber a{-INF, 0.0};

    auto result = abs(a);

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

// The two worked examples of the paper (§6.2, "Combined Operations"), computed through
// the operations (Lean: `abs_zero_div_zero_add_top`, `top_div_top_add_top`).

TEST(IntervalNumber, CombinedOperations_AbsOfZeroOverZeroPlusInfinity)
{
    // |0/0| + ∞ = ∞
    auto zero_div_zero = IntervalNumber(0.0) / IntervalNumber(0.0);
    auto abs_result = abs(zero_div_zero);
    auto final_result = abs_result + INF;

    EXPECT_EQ(zero_div_zero.getX0(), -INF);
    EXPECT_EQ(zero_div_zero.getX1(), INF);
    EXPECT_EQ(abs_result.getX0(), 0.0);
    EXPECT_EQ(abs_result.getX1(), INF);
    EXPECT_EQ(final_result.getX0(), INF);
    EXPECT_EQ(final_result.getX1(), INF);
}

TEST(IntervalNumber, CombinedOperations_InfinityOverInfinityPlusInfinity)
{
    // (∞/∞) + ∞ = ∞
    auto inf_div_inf = IntervalNumber(INF) / IntervalNumber(INF);
    auto result = inf_div_inf + INF;

    EXPECT_EQ(inf_div_inf.getX0(), 0.0);
    EXPECT_EQ(inf_div_inf.getX1(), INF);
    EXPECT_EQ(result.getX0(), INF);
    EXPECT_EQ(result.getX1(), INF);
}

// Additional edge case tests

TEST(IntervalNumber, DivisionIntervalContainingZero)
{
    // Division by interval containing zero should handle carefully
    IntervalNumber a{10.0, 20.0};
    IntervalNumber b{0.0, 2.0};
    
    auto result = a / b;
    
    // [10,20] / [0,2] = [10,20] * [1/2, 1/0] = [10,20] * [0.5, INF]
    EXPECT_EQ(result.getX0(), 5.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, MultiplicationZeroInterval)
{
    // [0,0] * I = [0,0] for a bounded I. For an unbounded I the product is
    // not [0,0]: Rules I and II apply (see RuleI_ZeroTimesInfinity).
    IntervalNumber a{0.0};
    IntervalNumber b{-10.0, 10.0};
    
    auto result = a * b;
    
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 0.0);
}

TEST(IntervalNumber, DivisionNegativeInfinity)
{
    // [-INF,-INF] / [2,3]
    IntervalNumber a{-INF};
    IntervalNumber b{2.0, 3.0};
    
    auto result = a / b;
    
    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), -INF);
}

TEST(IntervalNumber, AdditionNegativeInfinity)
{
    // [-INF, -INF] + [1, 2]
    IntervalNumber a{-INF};
    IntervalNumber b{1.0, 2.0};
    
    auto result = a + b;
    
    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), -INF);
}

TEST(IntervalNumber, SubtractionWithNegativeInfinity)
{
    // [1, 2] - [-INF, -INF]
    IntervalNumber a{1.0, 2.0};
    IntervalNumber b{-INF};
    
    auto result = a - b;
    
    EXPECT_EQ(result.getX0(), INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, MultiplicationBothNegativeInfinity)
{
    // [-INF, -1] * [-INF, -2]
    IntervalNumber a{-INF, -1.0};
    IntervalNumber b{-INF, -2.0};
    
    auto result = a * b;
    
    EXPECT_EQ(result.getX0(), 2.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, DivisionByNegativeInfinity)
{
    // [10, 20] / [-INF, -INF]
    IntervalNumber a{10.0, 20.0};
    IntervalNumber b{-INF};
    
    auto result = a / b;
    
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 0.0);
}

TEST(IntervalNumber, NaNPropagation)
{
    // NaN should propagate through operations
    IntervalNumber a{QUIET_NAN};
    IntervalNumber b{5.0};
    
    auto result1 = a * b;
    auto result2 = a + b;
    auto result3 = a - b;
    auto result4 = a / b;
    
    EXPECT_TRUE(std::isnan(result1.getX0()));
    EXPECT_TRUE(std::isnan(result2.getX0()));
    EXPECT_TRUE(std::isnan(result3.getX0()));
    EXPECT_TRUE(std::isnan(result4.getX0()));
}

// Power operation tests

TEST(IntervalNumber, Power_IndeterminateForm_0_pow_0)
{
    // 0^0 = [0, ∞]in
    IntervalNumber a{0.0};
    IntervalNumber exp{0.0};
    
    auto result = a.pow(exp);
    
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Power_IndeterminateForm_1_pow_Infinity)
{
    // 1^∞ = [0, ∞]in
    IntervalNumber a{1.0};
    IntervalNumber exp{INF};
    
    auto result = a.pow(exp);
    
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Power_IndeterminateForm_Infinity_pow_0)
{
    // ∞^0 = [0, ∞]in
    IntervalNumber a{INF};
    IntervalNumber exp{0.0};
    
    auto result = a.pow(exp);
    
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Power_IndeterminateForm_BaseContainsZero_pow_0)
{
    // [0,1]^0 = [0, ∞]in (V^ at the (0,0) corner)
    IntervalNumber a{0.0, 1.0};
    auto result = a.pow(IntervalNumber{0.0});
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Power_IndeterminateForm_BaseContainsPosInf_pow_0)
{
    // [1,∞]^0 = [0, ∞]in (V^ at the (+inf,0) corner)
    IntervalNumber a{1.0, INF};
    auto result = a.pow(IntervalNumber{0.0});
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Power_NegativeInfinity_pow_0_IsOne)
{
    // (-inf)^0 = [1, 1]in. The point (-inf, 0) is not an indeterminate form:
    // a real power of a negative base has an integer exponent, and x^0 = 1
    // (paper §4.7 and Theorem 6.1; Lean: `bot_pow_zero`, `LpowInt_bot_zero_eq`).
    IntervalNumber a{-INF};
    auto result = a.pow(IntervalNumber{0.0});
    EXPECT_EQ(result.getX0(), 1.0);
    EXPECT_EQ(result.getX1(), 1.0);

    // The same for every base interval that contains -inf but neither 0 nor +inf.
    EXPECT_EQ(IntervalNumber(-INF, -1.0).pow(IntervalNumber{0.0}), IntervalNumber(1.0));
    EXPECT_EQ(IntervalNumber(-INF, -2.0).pow(IntervalNumber{0.0}), IntervalNumber(1.0));

    // A base that also contains 0 or +inf meets an indeterminate point.
    EXPECT_EQ(IntervalNumber(-INF, 0.0).pow(IntervalNumber{0.0}), IntervalNumber(0.0, INF));
    EXPECT_EQ(IntervalNumber(-INF, INF).pow(IntervalNumber{0.0}), IntervalNumber(0.0, INF));
}

TEST(IntervalNumber, Power_IndeterminateForm_1_pow_NegInfinity)
{
    // 1^(-∞) = [0, ∞]in (signed variant per V^)
    IntervalNumber a{1.0};
    auto result = a.pow(IntervalNumber{-INF});
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Power_PositiveInteger)
{
    // [2, 3]^2 = [4, 9]
    IntervalNumber a{2.0, 3.0};
    
    auto result = a.pow(IntervalNumber(2.0));
    
    EXPECT_EQ(result.getX0(), 4.0);
    EXPECT_EQ(result.getX1(), 9.0);
}

TEST(IntervalNumber, Power_PositiveInteger_Negative)
{
    // [-3, -2]^2 = [4, 9]
    IntervalNumber a{-3.0, -2.0};
    
    auto result = a.pow(IntervalNumber(2.0));
    
    EXPECT_EQ(result.getX0(), 4.0);
    EXPECT_EQ(result.getX1(), 9.0);
}

TEST(IntervalNumber, Power_EvenExponent_SpanningZero)
{
    // [-2, 3]^2 = [0, 9] (even exponent)
    IntervalNumber a{-2.0, 3.0};
    
    auto result = a.pow(IntervalNumber(2.0));
    
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 9.0);
}

TEST(IntervalNumber, Power_OddExponent)
{
    // [2, 3]^3 = [8, 27]
    IntervalNumber a{2.0, 3.0};
    
    auto result = a.pow(IntervalNumber(3.0));
    
    EXPECT_EQ(result.getX0(), 8.0);
    EXPECT_EQ(result.getX1(), 27.0);
}

TEST(IntervalNumber, Power_FractionalExponent)
{
    // [4, 9]^0.5 = [2, 3] (square root)
    IntervalNumber a{4.0, 9.0};
    
    auto result = a.pow(IntervalNumber(0.5));
    
    EXPECT_DOUBLE_EQ(result.getX0(), 2.0);
    EXPECT_DOUBLE_EQ(result.getX1(), 3.0);
}

TEST(IntervalNumber, Power_NegativeExponent)
{
    // [2, 4]^-1 = [0.25, 0.5]
    IntervalNumber a{2.0, 4.0};
    
    auto result = a.pow(IntervalNumber(-1.0));
    
    EXPECT_DOUBLE_EQ(result.getX0(), 0.25);
    EXPECT_DOUBLE_EQ(result.getX1(), 0.5);
}

TEST(IntervalNumber, Power_OddExponent_NegativeBase)
{
    // [-3, -2]^3 = [(-3)^3, (-2)^3] = [-27, -8]: for an odd exponent the power is
    // increasing on the whole line, negative bases included (Lean: `pow_odd`).
    IntervalNumber base{-3.0, -2.0};

    auto result = base.pow(IntervalNumber(3.0));

    EXPECT_EQ(result.getX0(), -27.0);
    EXPECT_EQ(result.getX1(), -8.0);
}

TEST(IntervalNumber, Power_NegativeOddExponent_NegativeBase)
{
    // [-4, -2]^(-1) = [(-2)^(-1), (-4)^(-1)] = [-0.5, -0.25]: for a negative exponent
    // n with odd -n the power is decreasing on the negative half line
    // (Lean: `pow_zneg_neg_odd`).
    IntervalNumber base{-4.0, -2.0};

    auto result = base.pow(IntervalNumber(-1.0));

    EXPECT_EQ(result.getX0(), -0.5);
    EXPECT_EQ(result.getX1(), -0.25);
}

TEST(IntervalNumber, Power_NegativeEvenExponent_NegativeBase)
{
    // [-4, -2]^(-2) = [(-4)^(-2), (-2)^(-2)] = [0.0625, 0.25]: for a negative exponent
    // n with even -n the power is increasing on the negative half line
    // (Lean: `pow_zneg_neg_even`).
    IntervalNumber base{-4.0, -2.0};

    auto result = base.pow(IntervalNumber(-2.0));

    EXPECT_EQ(result.getX0(), 0.0625);
    EXPECT_EQ(result.getX1(), 0.25);
}

TEST(IntervalNumber, Power_ZeroExponent)
{
    // [5, 10]^0 = [1, 1]
    IntervalNumber a{5.0, 10.0};
    
    auto result = a.pow(IntervalNumber(0.0));
    
    EXPECT_EQ(result.getX0(), 1.0);
    EXPECT_EQ(result.getX1(), 1.0);
}

TEST(IntervalNumber, Power_LargeExponent)
{
    // [2, 2]^10 = [1024, 1024]
    IntervalNumber a{2.0};
    
    auto result = a.pow(IntervalNumber(10.0));
    
    EXPECT_DOUBLE_EQ(result.getX0(), 1024.0);
    EXPECT_DOUBLE_EQ(result.getX1(), 1024.0);
}

TEST(IntervalNumber, Power_GlobalFunction)
{
    // Test global pow function with scalar (converted to interval)
    IntervalNumber a{2.0, 3.0};
    
    auto result = pow(a, 2.0);
    
    EXPECT_EQ(result.getX0(), 4.0);
    EXPECT_EQ(result.getX1(), 9.0);
}

// Interval to interval power tests

TEST(IntervalNumber, Power_IntervalToInterval_Simple)
{
    // [2, 3]^[2, 2] = [4, 9]
    IntervalNumber base{2.0, 3.0};
    IntervalNumber exp{2.0};
    
    auto result = base.pow(exp);
    
    EXPECT_EQ(result.getX0(), 4.0);
    EXPECT_EQ(result.getX1(), 9.0);
}

TEST(IntervalNumber, Power_IntervalToInterval_Range)
{
    // [2, 2]^[1, 3] = [2, 8]
    IntervalNumber base{2.0};
    IntervalNumber exp{1.0, 3.0};
    
    auto result = base.pow(exp);
    
    EXPECT_EQ(result.getX0(), 2.0);
    EXPECT_EQ(result.getX1(), 8.0);
}

TEST(IntervalNumber, Power_IntervalToInterval_BothRanges)
{
    // [2, 3]^[1, 2] should compute 2^1, 2^2, 3^1, 3^2 = 2, 4, 3, 9 -> [2, 9]
    IntervalNumber base{2.0, 3.0};
    IntervalNumber exp{1.0, 2.0};
    
    auto result = base.pow(exp);
    
    EXPECT_EQ(result.getX0(), 2.0);
    EXPECT_EQ(result.getX1(), 9.0);
}

TEST(IntervalNumber, Power_IntervalToInterval_Indeterminate_0_0)
{
    // [0,0]^[0,0] = [0, ∞]in
    IntervalNumber base{0.0};
    IntervalNumber exp{0.0};
    
    auto result = base.pow(exp);
    
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Power_IntervalToInterval_Indeterminate_1_Inf)
{
    // [1,1]^[∞,∞] = [0, ∞]in
    IntervalNumber base{1.0};
    IntervalNumber exp{INF};
    
    auto result = base.pow(exp);
    
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Power_IntervalToInterval_Indeterminate_Inf_0)
{
    // [∞,∞]^[0,0] = [0, ∞]in
    IntervalNumber base{INF};
    IntervalNumber exp{0.0};
    
    auto result = base.pow(exp);
    
    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, Power_IntervalToInterval_ContainsOne)
{
    // [0.5, 2]^[0.5, 1.5] should include 1^anything = 1
    IntervalNumber base{0.5, 2.0};
    IntervalNumber exp{0.5, 1.5};
    
    auto result = base.pow(exp);
    
    // Result should contain 1 and range from min to max of all combinations
    EXPECT_LE(result.getX0(), 1.0);
    EXPECT_GE(result.getX1(), 1.0);
}

TEST(IntervalNumber, Power_IntervalToInterval_GlobalFunction)
{
    // Test global pow function with interval exponent
    IntervalNumber base{2.0, 3.0};
    IntervalNumber exp{2.0};
    
    auto result = pow(base, exp);
    
    EXPECT_EQ(result.getX0(), 4.0);
    EXPECT_EQ(result.getX1(), 9.0);
}

TEST(IntervalNumber, Power_IntervalToInterval_NegativeExponent)
{
    // [2, 4]^[-1, -1] = [0.25, 0.5]
    IntervalNumber base{2.0, 4.0};
    IntervalNumber exp{-1.0};
    
    auto result = base.pow(exp);
    
    EXPECT_DOUBLE_EQ(result.getX0(), 0.25);
    EXPECT_DOUBLE_EQ(result.getX1(), 0.5);
}

TEST(IntervalNumber, Power_IntervalToInterval_FractionalExponents)
{
    // [4, 9]^[0.5, 0.5] = [2, 3]
    IntervalNumber base{4.0, 9.0};
    IntervalNumber exp{0.5};
    
    auto result = base.pow(exp);
    
    EXPECT_DOUBLE_EQ(result.getX0(), 2.0);
    EXPECT_DOUBLE_EQ(result.getX1(), 3.0);
}

// =====================================================================
// Regression tests for fixes to reciprocal / division / abs / power.
// These cover correctness gaps identified during the scientific review
// of the paper.
// =====================================================================

TEST(IntervalNumber, ReciprocalOfZeroSpanningInterval)
{
    // 1 / [-1, 1]: divisor strictly contains zero, true reciprocal is
    // (-inf, -1] U [1, inf); the convex hull is [-inf, inf].
    IntervalNumber a{1.0};
    IntervalNumber b{-1.0, 1.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, DivisionByZeroSpanningInterval_NumeratorPositive)
{
    // [2, 2] / [-1, 1] should be [-inf, inf], not [-2, 2].
    IntervalNumber a{2.0};
    IntervalNumber b{-1.0, 1.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, DivisionByZeroSpanningInterval_AsymmetricSpan)
{
    // [1, 1] / [-2, 3]: divisor strictly contains zero -> hull [-inf, inf].
    IntervalNumber a{1.0};
    IntervalNumber b{-2.0, 3.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, DivisionByLeftZeroBoundary)
{
    // [1, 1] / [-2, 0]: divisor approaches zero from the negative side.
    // Reciprocal is [-inf, -0.5], so result is [-inf, -0.5].
    IntervalNumber a{1.0};
    IntervalNumber b{-2.0, 0.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), -0.5);
}

TEST(IntervalNumber, DivisionByPointZero_NonZeroNumerator)
{
    // x / [0, 0] for x != 0: division is total on \mathcal{I}; result is the
    // full hull [-inf, inf] (paper §4.5).
    IntervalNumber a{5.0};
    IntervalNumber b{0.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, DivisionByPointZero_NegativeNumerator)
{
    IntervalNumber a{-3.0};
    IntervalNumber b{0.0};

    auto result = a / b;

    EXPECT_EQ(result.getX0(), -INF);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, AbsoluteValueOfPositiveInfinityInterval)
{
    // |[0, +inf]| = [0, +inf]. Order-based definition must avoid 0*inf = NaN.
    IntervalNumber a{0.0, INF};

    auto result = a.abs();

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, AbsoluteValueOfNegativeInfinityInterval)
{
    // |[-inf, 0]| = [0, +inf].
    IntervalNumber a{-INF, 0.0};

    auto result = a.abs();

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, AbsoluteValueOfFullExtendedInterval)
{
    // |[-inf, +inf]| = [0, +inf].
    IntervalNumber a{-INF, INF};

    auto result = a.abs();

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), INF);
}

TEST(IntervalNumber, AbsoluteValuePreservesOrderForAsymmetricSpan)
{
    // |[-1, 5]| = [0, 5] (largest of |x0|, |x1| is 5).
    IntervalNumber a{-1.0, 5.0};

    auto result = a.abs();

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 5.0);

    // |[-7, 3]| = [0, 7].
    IntervalNumber b{-7.0, 3.0};

    auto result_b = b.abs();

    EXPECT_EQ(result_b.getX0(), 0.0);
    EXPECT_EQ(result_b.getX1(), 7.0);
}

TEST(IntervalNumber, PowerNegativeBaseNonIntegerExponent_ReturnsNaN)
{
    // (-2)^0.5 is not real-valued; power must signal partiality with NaN
    // rather than silently producing a misleading interval.
    IntervalNumber base{-2.0};
    IntervalNumber exp{0.5};

    auto result = base.pow(exp);

    EXPECT_TRUE(std::isnan(result.getX0()));
    EXPECT_TRUE(std::isnan(result.getX1()));
}

TEST(IntervalNumber, PowerSpanningZeroBaseNonIntegerExponent_ReturnsNaN)
{
    // [-1, 4]^0.5: lower corner (-1)^0.5 is not real -> NaN.
    IntervalNumber base{-1.0, 4.0};
    IntervalNumber exp{0.5};

    auto result = base.pow(exp);

    EXPECT_TRUE(std::isnan(result.getX0()));
    EXPECT_TRUE(std::isnan(result.getX1()));
}

// ---------------------------------------------------------------------
// Inclusion monotonicity (paper Prop. 5.3 + Remark 5.4).
// Monotonicity holds for +, -, *, |.| and exponentiation, but FAILS for
// the reciprocal / division at the degenerate divisor [0,0]: a narrower
// divisor ([0,0]) yields a wider reciprocal than a wider one-sided
// divisor ([0,2] / [-2,0]). These tests pin that documented exception.
// ---------------------------------------------------------------------

TEST(IntervalNumber, MonotonicityHoldsForMultiplication)
{
    // [1,1] subset [0,2] and [INF,INF] subset [1,INF]; products stay nested.
    auto small = IntervalNumber(1.0) * IntervalNumber(INF);          // [INF,INF]
    auto big   = IntervalNumber(0.0, 2.0) * IntervalNumber(1.0, INF); // [0,INF]
    EXPECT_TRUE(big.getX0() <= small.getX0() && small.getX1() <= big.getX1());
}

TEST(IntervalNumber, MonotonicityFailsForReciprocalAtPointZero)
{
    // [0,0] subset [0,2], yet 1/[0,0] = [-INF,INF] is NOT a subset of
    // 1/[0,2] = [0.5, INF].  (paper Remark 5.4)
    auto recipPointZero = IntervalNumber(1.0) / IntervalNumber(0.0);       // [-INF, INF]
    auto recipOneSided  = IntervalNumber(1.0) / IntervalNumber(0.0, 2.0);  // [0.5, INF]

    EXPECT_EQ(recipPointZero.getX0(), -INF);
    EXPECT_EQ(recipPointZero.getX1(), INF);
    EXPECT_EQ(recipOneSided.getX0(), 0.5);
    EXPECT_EQ(recipOneSided.getX1(), INF);

    // The wider divisor produces the narrower reciprocal: monotonicity fails.
    const bool isSubset =
        (recipOneSided.getX0() <= recipPointZero.getX0()) &&
        (recipPointZero.getX1() <= recipOneSided.getX1());
    EXPECT_FALSE(isSubset);
}

TEST(IntervalNumber, MonotonicityFailsForReciprocalAtPointZeroNegativeSide)
{
    // [0,0] subset [-2,0], yet 1/[0,0] = [-INF,INF] is NOT a subset of
    // 1/[-2,0] = [-INF, -0.5].  (paper Remark 5.4)
    auto recipPointZero = IntervalNumber(1.0) / IntervalNumber(0.0);        // [-INF, INF]
    auto recipOneSided  = IntervalNumber(1.0) / IntervalNumber(-2.0, 0.0);  // [-INF, -0.5]

    EXPECT_EQ(recipOneSided.getX0(), -INF);
    EXPECT_EQ(recipOneSided.getX1(), -0.5);

    const bool isSubset =
        (recipOneSided.getX0() <= recipPointZero.getX0()) &&
        (recipPointZero.getX1() <= recipOneSided.getX1());
    EXPECT_FALSE(isSubset);
}

// ---------------------------------------------------------------------
// Admissible-domain gating for exponentiation (paper Def. 4.7).
// Inputs outside the admissible domain are mathematically undefined and
// must return NaN rather than a fabricated interval.
// ---------------------------------------------------------------------

TEST(IntervalNumber, PowerNonAdmissible_NegativeIntegerExponent_ZeroSpanningBase_ReturnsNaN)
{
    // [-1, 4]^(-2): exponent is a negative integer but 0 in base, so case (iv)
    // does not apply and the pair is non-admissible -> NaN.
    IntervalNumber base{-1.0, 4.0};
    IntervalNumber exp{-2.0};

    auto result = base.pow(exp);

    EXPECT_TRUE(std::isnan(result.getX0()));
    EXPECT_TRUE(std::isnan(result.getX1()));
}

TEST(IntervalNumber, PowerNonAdmissible_NegativeExponentInterval_ZeroBase_ReturnsNaN)
{
    // [0, 2]^[-1, 1]: reaches 0^y with y < 0; non-admissible -> NaN.
    IntervalNumber base{0.0, 2.0};
    IntervalNumber exp{-1.0, 1.0};

    auto result = base.pow(exp);

    EXPECT_TRUE(std::isnan(result.getX0()));
    EXPECT_TRUE(std::isnan(result.getX1()));
}

TEST(IntervalNumber, PowerAdmissible_NonNegativeBase_NonNegativeExponentInterval)
{
    // [0, 2]^[1, 3] is admissible (case ii); no indeterminate corner is
    // reached, so the result is the plain image hull [0, 8].
    IntervalNumber base{0.0, 2.0};
    IntervalNumber exp{1.0, 3.0};

    auto result = base.pow(exp);

    EXPECT_EQ(result.getX0(), 0.0);
    EXPECT_EQ(result.getX1(), 8.0);
}

// =====================================================================
// Regression tests for results established by the Lean formalization
// (lean/). The exhaustive tests enumerate all 28 interval numbers whose
// endpoints lie in a finite grid. They are conformance checks of the
// implementation against laws proved in Lean, not proofs themselves.
// =====================================================================

namespace
{

constexpr std::array<double, 7u> kGrid{{-INF, -2.0, -1.0, 0.0, 1.0, 2.0, INF}};

// All 28 interval numbers with endpoints in kGrid.
const std::vector<IntervalNumber>& gridIntervals()
{
    static const std::vector<IntervalNumber> intervals = [] {
        std::vector<IntervalNumber> result;
        for (double x0 : kGrid)
        {
            for (double x1 : kGrid)
            {
                if (x0 <= x1)
                {
                    result.emplace_back(x0, x1);
                }
            }
        }
        return result;
    }();
    return intervals;
}

// Equality that treats two NaN intervals as equal.
bool sameInterval(const IntervalNumber& a, const IntervalNumber& b)
{
    if (a.isNaN() || b.isNaN())
    {
        return a.isNaN() && b.isNaN();
    }
    return a == b;
}

// Inclusion of intervals, as sets.
bool isSubset(const IntervalNumber& a, const IntervalNumber& b)
{
    return b.getX0() <= a.getX0() && a.getX1() <= b.getX1();
}

// The sign of an extended real, with the infinities kept apart (paper Proposition 5.13; Lean:
// `sgn`): -inf, -1, 0, 1 or +inf.
double signOf(double x)
{
    if (std::isinf(x) || x == 0.0)
    {
        return x;
    }
    return x > 0.0 ? 1.0 : -1.0;
}

// The sign of an interval number: the interval number of the signs of its endpoints (Lean:
// `sgnI`).
IntervalNumber signOf(const IntervalNumber& interval)
{
    return IntervalNumber(signOf(interval.getX0()), signOf(interval.getX1()));
}

} // namespace

// ---------------------------------------------------------------------
// Findings about the definitions (documented limitations).
// ---------------------------------------------------------------------

TEST(IntervalNumber, Formalization_OmegaIsIdempotentNegOmegaIsNot)
{
    // Omega * Omega = Omega, but (-Omega) * (-Omega) = [-inf, +inf]: the
    // corner (-inf, 0) is indeterminate and Rule II supplies -inf.
    const IntervalNumber omega{0.0, INF};
    const IntervalNumber neg_omega{-INF, 0.0};
    const IntervalNumber full{-INF, INF};

    EXPECT_EQ(omega * omega, omega);
    EXPECT_EQ(neg_omega * neg_omega, full);
}

// ---------------------------------------------------------------------
// Division by the point [-inf, -inf]: the signed zero 0⁻ of Rule II
// (paper Def. 4.5; lean/IntervalNumbers/Div.lean, `div_neg_top`).
// ---------------------------------------------------------------------

TEST(IntervalNumber, SignedZero_QuotientByNegativeInfinityIsNegatedProductWithZero)
{
    // I / [-inf, -inf] := (-I) * [0, 0] for every grid interval I.
    const IntervalNumber neg_inf{-INF};

    for (const auto& a : gridIntervals())
    {
        EXPECT_EQ(a / neg_inf, (-a) * IntervalNumber(0.0)) << a.toString();
    }
}

TEST(IntervalNumber, SignedZero_SignReflectedQuotientsAreLimitHulls)
{
    // The assigned intervals contain the limits of quotients of sequences
    // diverging with the stated signs: n/(-n) -> -1 lies in
    // (+inf)/(-inf) = [-inf, 0], and (-n)/(-n) -> 1 lies in (-inf)/(-inf) =
    // [0, +inf] (paper Theorem 6.1; Lean: `hullSet_Ldiv_top_bot`,
    // `hullSet_Ldiv_bot_top`, `hullSet_Ldiv_bot_bot`).
    const IntervalNumber pos_inf{INF};
    const IntervalNumber neg_inf{-INF};

    EXPECT_EQ(pos_inf / pos_inf, IntervalNumber(0.0, INF));
    EXPECT_EQ(pos_inf / neg_inf, IntervalNumber(-INF, 0.0));
    EXPECT_EQ(neg_inf / neg_inf, IntervalNumber(0.0, INF));
    EXPECT_EQ(neg_inf / pos_inf, IntervalNumber(-INF, 0.0));
}

TEST(IntervalNumber, SignedZero_ReciprocalOfNegativeInfinityIsAnUnsignedZero)
{
    // c / (-inf) = (-c) * [0, 0] = [0, 0] for finite c, and the endpoints are
    // plain zeros: no signed zero leaks out of the implementation.
    const IntervalNumber neg_inf{-INF};

    EXPECT_EQ(IntervalNumber(1.0) / neg_inf, IntervalNumber(0.0));
    EXPECT_EQ(IntervalNumber(-1.0) / neg_inf, IntervalNumber(0.0));
    EXPECT_EQ(IntervalNumber(-20.0, -10.0) / neg_inf, IntervalNumber(0.0));
    EXPECT_EQ(IntervalNumber(-INF, 0.0) / neg_inf, IntervalNumber(0.0, INF));
    EXPECT_EQ(IntervalNumber(-INF, INF) / neg_inf, IntervalNumber(-INF, INF));

    // For a positive dividend the product (-c) * 0 is the negative zero of the
    // floating-point arithmetic, which compares equal to zero; the sign bit shows
    // that it is normalized. The same holds for a negative zero that is passed to
    // the constructor or produced by a negation.
    for (const IntervalNumber& zero : {IntervalNumber(1.0) / neg_inf, IntervalNumber(3.0, 5.0) / neg_inf,
                                       IntervalNumber(-3.0) / neg_inf, IntervalNumber(-0.0),
                                       IntervalNumber(-0.0, -0.0), -IntervalNumber(0.0)})
    {
        EXPECT_EQ(zero, IntervalNumber(0.0));
        EXPECT_FALSE(std::signbit(zero.getX0()));
        EXPECT_FALSE(std::signbit(zero.getX1()));
    }
    EXPECT_FALSE(std::signbit((-IntervalNumber(0.0, 1.0)).getX1()));
    EXPECT_FALSE(std::signbit(IntervalNumber(-0.0, 1.0).getX0()));
}

// ---------------------------------------------------------------------
// Algebraic laws proved in lean/IntervalNumbers/Algebra.lean.
// ---------------------------------------------------------------------

TEST(IntervalNumber, Formalization_MultiplicationIsCommutative)
{
    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            EXPECT_EQ(a * b, b * a) << a.toString() << " * " << b.toString();
        }
    }
}

TEST(IntervalNumber, Formalization_AdditionIsCommutative)
{
    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            EXPECT_EQ(a + b, b + a) << a.toString() << " + " << b.toString();
        }
    }
}

TEST(IntervalNumber, Formalization_AdditionIsAssociative)
{
    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            for (const auto& c : gridIntervals())
            {
                EXPECT_EQ((a + b) + c, a + (b + c))
                    << a.toString() << " + " << b.toString() << " + " << c.toString();
            }
        }
    }
}

TEST(IntervalNumber, Formalization_ZeroIsAdditiveIdentity)
{
    const IntervalNumber zero{0.0};

    for (const auto& a : gridIntervals())
    {
        EXPECT_EQ(a + zero, a);
        EXPECT_EQ(zero + a, a);
    }
}

TEST(IntervalNumber, Formalization_SubtractionIsAdditionOfNegation)
{
    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            EXPECT_EQ(a - b, a + (-b)) << a.toString() << " - " << b.toString();
        }
    }
}

TEST(IntervalNumber, Formalization_SubDistributivity)
{
    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            for (const auto& c : gridIntervals())
            {
                EXPECT_TRUE(isSubset(a * (b + c), a * b + a * c))
                    << a.toString() << " * (" << b.toString() << " + " << c.toString() << ")";
                EXPECT_TRUE(isSubset((a + b) * c, a * c + b * c))
                    << "(" << a.toString() << " + " << b.toString() << ") * " << c.toString();
            }
        }
    }
}

TEST(IntervalNumber, Formalization_DistributivityFails)
{
    const IntervalNumber neg_inf{-INF, -INF};
    const IntervalNumber neg_omega{-INF, 0.0};

    // (-inf) + [-inf, 0] = [-inf, -inf], and (-inf) * (-inf) = (+inf)...
    EXPECT_EQ(neg_inf * (neg_inf + neg_omega), IntervalNumber(INF, INF));
    // ...but (-inf) * (-inf) + (-inf) * [-inf, 0] = (+inf) + [-inf, +inf].
    EXPECT_EQ(neg_inf * neg_inf + neg_inf * neg_omega, IntervalNumber(-INF, INF));

    // The signs of the endpoints do not decide distributivity, as they decide associativity
    // (paper §7.3): [1, 1] and [1, 2] have the same sign, and with J = [-1, -1] and K = [1, 1]
    // the law I * (J + K) = I * J + I * K holds for the first and fails for the second.
    const IntervalNumber j{-1.0, -1.0};
    const IntervalNumber k{1.0, 1.0};
    const IntervalNumber point{1.0, 1.0};
    const IntervalNumber wide{1.0, 2.0};
    EXPECT_EQ(signOf(point), signOf(wide));
    EXPECT_EQ(point * (j + k), point * j + point * k);
    EXPECT_EQ(wide * (j + k), IntervalNumber(0.0, 0.0));
    EXPECT_EQ(wide * j + wide * k, IntervalNumber(-1.0, 1.0));
}

TEST(IntervalNumber, Formalization_FloatingPointHoldsSubDistributivityOnlyUpToRounding)
{
    // Sub-distributivity (and the other inclusion laws) are statements about the
    // extended reals, proved in lean/. In floating point, a * (b + c) and
    // a * b + a * c round along different paths, so their endpoints may differ
    // by a few ulps: here 68.376516 against 68.37651600000001. The
    // implementation does not round outward, so on this input the law holds
    // only up to rounding, not as an exact inclusion.
    const IntervalNumber a{-5.244, 0.0};
    const IntervalNumber b{-8.864, 6.837};
    const IntervalNumber c{-4.175, 8.795};
    const IntervalNumber lhs = a * (b + c);
    const IntervalNumber rhs = a * b + a * c;

    // The endpoints differ, but by rounding only.
    EXPECT_NE(lhs, rhs);

    const double tolerance = 8.0 * std::numeric_limits<double>::epsilon() * 128.0;
    EXPECT_LE(rhs.getX0() - lhs.getX0(), tolerance);
    EXPECT_GE(rhs.getX0() - lhs.getX0(), -tolerance);
    EXPECT_LE(lhs.getX1() - rhs.getX1(), tolerance);
    EXPECT_GE(lhs.getX1() - rhs.getX1(), -tolerance);

    // With exactly representable endpoints the law holds exactly.
    const IntervalNumber e{-5.25, 0.0};
    const IntervalNumber f{-8.875, 6.875};
    const IntervalNumber g{-4.125, 8.75};
    EXPECT_EQ(e * (f + g), e * f + e * g);
}

// ---------------------------------------------------------------------
// Inclusion monotonicity (paper Prop. 5.3, Remark 5.4).
// ---------------------------------------------------------------------

TEST(IntervalNumber, Formalization_OperationsAreInclusionMonotone)
{
    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            if (!isSubset(a, b))
            {
                continue;
            }

            EXPECT_TRUE(isSubset(abs(a), abs(b)));

            for (const auto& c : gridIntervals())
            {
                for (const auto& d : gridIntervals())
                {
                    if (isSubset(c, d))
                    {
                        EXPECT_TRUE(isSubset(a + c, b + d));
                        EXPECT_TRUE(isSubset(a - c, b - d));
                        EXPECT_TRUE(isSubset(a * c, b * d));
                    }
                }
            }
        }
    }
}

TEST(IntervalNumber, Formalization_ReciprocalAndDivisionMonotoneAwayFromPointZero)
{
    // Lean: `recip_mono` (Reciprocal.lean) and `div_mono` (Algebra.lean): away
    // from the divisor [0, 0], division is monotone in both arguments. The
    // point divisor [-inf, -inf] is included, which is what the signed zero
    // achieves.
    const IntervalNumber one{1.0};
    const IntervalNumber point_zero{0.0};

    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            if (isSubset(a, b) && !(a == point_zero))
            {
                EXPECT_TRUE(isSubset(one / a, one / b));

                for (const auto& c : gridIntervals())
                {
                    EXPECT_TRUE(isSubset(c / a, c / b));
                }
            }
        }
    }
}

TEST(IntervalNumber, Formalization_PointEmbedding)
{
    const IntervalNumber full{-INF, INF};

    for (double r : kGrid)
    {
        for (double s : kGrid)
        {
            const IntervalNumber a{r};
            const IntervalNumber b{s};

            // Multiplication: the product, or the foundation interval.
            IntervalNumber expected_product{r * s};
            if (r == 0.0 && std::isinf(s))
            {
                expected_product = (s > 0.0) ? IntervalNumber(0.0, INF) : IntervalNumber(-INF, 0.0);
            }
            if (s == 0.0 && std::isinf(r))
            {
                expected_product = (r > 0.0) ? IntervalNumber(0.0, INF) : IntervalNumber(-INF, 0.0);
            }
            EXPECT_EQ(a * b, expected_product) << r << " * " << s;

            // Addition: the sum, or the full range at inf + (-inf).
            const IntervalNumber expected_sum =
                (std::isinf(r) && std::isinf(s) && r != s) ? full : IntervalNumber(r + s);
            EXPECT_EQ(a + b, expected_sum) << r << " + " << s;

            // Subtraction: the difference, or the full range at inf - inf.
            const IntervalNumber expected_difference =
                (r == s && std::isinf(r)) ? full : IntervalNumber(r - s);
            EXPECT_EQ(a - b, expected_difference) << r << " - " << s;
        }
    }
}

// ---------------------------------------------------------------------
// Negation, join and meet.
// ---------------------------------------------------------------------

TEST(IntervalNumber, Negation_IsInvolutionAndScalarMultiplicationByMinusOne)
{
    for (const auto& a : gridIntervals())
    {
        EXPECT_EQ(-(-a), a);
        EXPECT_EQ(-a, -1.0 * a);
    }

    EXPECT_TRUE((-IntervalNumber(QUIET_NAN)).isNaN());
}

TEST(IntervalNumber, Join_ContainsBothOperandsAndIsAbsorbedByFullRange)
{
    const IntervalNumber full{-INF, INF};

    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            EXPECT_TRUE(isSubset(a, join(a, b)));
            EXPECT_TRUE(isSubset(b, join(a, b)));
            EXPECT_EQ(join(a, full), full);
            EXPECT_EQ(join(a, b), IntervalNumber(std::min(a.getX0(), b.getX0()),
                std::max(a.getX1(), b.getX1())));
        }
    }

    EXPECT_TRUE(join(IntervalNumber(QUIET_NAN), full).isNaN());
}

TEST(IntervalNumber, Join_IsCommutativeAssociativeIdempotent)
{
    for (const auto& a : gridIntervals())
    {
        EXPECT_EQ(join(a, a), a);

        for (const auto& b : gridIntervals())
        {
            EXPECT_EQ(join(a, b), join(b, a));

            for (const auto& c : gridIntervals())
            {
                EXPECT_EQ(join(join(a, b), c), join(a, join(b, c)));
            }
        }
    }
}

TEST(IntervalNumber, Meet_IsCommutativeAssociativeIdempotent)
{
    for (const auto& a : gridIntervals())
    {
        EXPECT_EQ(meet(a, a), a);

        for (const auto& b : gridIntervals())
        {
            EXPECT_TRUE(sameInterval(meet(a, b), meet(b, a)));

            for (const auto& c : gridIntervals())
            {
                EXPECT_TRUE(sameInterval(meet(meet(a, b), c), meet(a, meet(b, c))));
            }
        }
    }
}

TEST(IntervalNumber, Meet_EmptyIntersectionIsNaN)
{
    const IntervalNumber nan(QUIET_NAN);

    // Disjoint intervals have no meet.
    EXPECT_TRUE(meet(IntervalNumber(1.0, 2.0), IntervalNumber(3.0, 4.0)).isNaN());

    // Touching intervals meet in the common point.
    EXPECT_EQ(meet(IntervalNumber(1.0, 2.0), IntervalNumber(2.0, 3.0)), IntervalNumber(2.0));

    // Unbounded intervals.
    EXPECT_EQ(meet(IntervalNumber(-INF, 0.0), IntervalNumber(0.0, INF)), IntervalNumber(0.0));
    EXPECT_EQ(meet(IntervalNumber(-INF, INF), IntervalNumber(1.0)), IntervalNumber(1.0));

    // NaN propagates.
    EXPECT_TRUE(meet(nan, IntervalNumber(1.0)).isNaN());
    EXPECT_TRUE(meet(IntervalNumber(1.0), nan).isNaN());
}

TEST(IntervalNumber, MeetAndJoin_SatisfyAbsorption)
{
    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            EXPECT_EQ(meet(a, join(a, b)), a);

            const IntervalNumber joined = join(a, meet(a, b));
            if (!joined.isNaN())
            {
                EXPECT_EQ(joined, a);
            }
        }
    }
}

// =====================================================================
// The admissible domain of exponentiation (paper Def. 4.7). Lean proves
// that the domain of Def. 4.7 consists exactly of the pairs (I, E) on
// which every point of I x E has a value under V^, and that I^E is
// undefined exactly off it (`admissible_iff`, `pow_eq_none_iff` in
// lean/IntervalNumbers/Pow.lean). The test compares the NaN gating of the
// implementation with the table of defined powers, transcribed once more
// below, for all pairs of grid intervals. It is a finite conformance
// check, not a proof.
// =====================================================================

namespace
{

// The table of defined powers of Section 4.7 at a single point, written
// out independently of `IntervalNumber::pow`: true exactly when x^y is
// defined in the extended reals, or (x, y) is one of the four
// indeterminate-form points, which receive the value {0, +inf}.
bool pointPowerDefined(double x, double y)
{
    if (x > 0.0)
    {
        // 0 < b <= inf: every exponent. The points 1^(+-inf) and inf^0 are
        // indeterminate and receive the value {0, +inf}.
        return true;
    }
    if (x == 0.0)
    {
        return y >= 0.0;                                            // 0 < e <= inf: 0; e = 0: indeterminate
    }

    // Remaining bases are negative, finite or -inf: integer exponents only
    // (and (-inf)^0 = 1, a value).
    return std::isfinite(y) && (std::floor(y) == y);
}

// Samples for the exponent. The half-integers make sure that every grid
// interval of exponents that is not a point contributes a non-integer
// exponent.
constexpr std::array<double, 11u> kExponentSamples{{-INF,
                                                    -2.0,
                                                    -1.5,
                                                    -1.0,
                                                    -0.5,
                                                    0.0,
                                                    0.5,
                                                    1.0,
                                                    1.5,
                                                    2.0,
                                                    INF}};

// True exactly when no sampled point of base x exponent has an undefined
// power.
bool sampledPairAdmissible(const IntervalNumber& base, const IntervalNumber& exponent)
{
    for (double x : kGrid)
    {
        for (double y : kExponentSamples)
        {
            if (base.getX0() <= x && x <= base.getX1() && exponent.getX0() <= y &&
                y <= exponent.getX1() && !pointPowerDefined(x, y))
            {
                return false;
            }
        }
    }
    return true;
}

} // namespace

TEST(IntervalNumber, PowerAdmissible_ExactlyThePairsOnWhichEveryPointHasAValue)
{
    std::size_t admissiblePairs = 0u;
    for (const auto& base : gridIntervals())
    {
        for (const auto& exponent : gridIntervals())
        {
            // A value exactly when no sampled point of I x E is undefined.
            const bool hasValue = !base.pow(exponent).isNaN();
            EXPECT_EQ(hasValue, sampledPairAdmissible(base, exponent))
                << base.toString() << " ^ " << exponent.toString();
            admissiblePairs += hasValue ? 1u : 0u;
        }
    }

    // The grid has 28 intervals, so 784 pairs; this pins the size of the check.
    EXPECT_EQ(gridIntervals().size(), 28u);
    // Admissible pairs, counted by hand from the four cases of Def. 4.7:
    // 84 (E = {n}, n in {0, 1, 2}) + 24 (E = {-1}, {-2}, 0 not in I)
    // + 10 (E = {inf}, x0 >= 0) + 6 (E = {-inf}, x0 > 0)
    // + 150 (21 non-point E: 6 with x0 > 0 each, and 4 x 6 with x0 = 0, y0 >= 0).
    EXPECT_EQ(admissiblePairs, 274u);
}

// =====================================================================
// Limit sets of the classical indeterminate forms
// (lean/IntervalNumbers/ClassicalLimits.lean). For each form, Lean proves
// that the set of limits of real sequences fitting the form is exactly the
// interval assigned to it, and that the assigned interval is the hull of
// that set. The tests below evaluate the formalized witness sequences at
// large indices and check that the interval the implementation assigns
// contains the values, the endpoint witnesses approaching their endpoints.
// They are numerical spot checks of the witnesses against the
// implementation; the proofs are in Lean.
// =====================================================================

namespace
{

// True if the value lies in the interval.
bool liesIn(const IntervalNumber& interval, double value)
{
    return interval.getX0() <= value && value <= interval.getX1();
}

// n + 1 = 2^30. Scaling by a power of two is exact in binary floating point,
// so the rational witnesses below reproduce their limits exactly.
constexpr double kPowerOfTwo = 1073741824.0;

} // namespace

TEST(IntervalNumber, LimitSet_ZeroOverZero)
{
    // 0/0 = [-inf, inf].  Witnesses (Lean: `LzeroDivZero_eq`), with m = n + 1:
    //   a_n = c / m,  b_n = 1 / m    -> c   (every real c)
    //   a_n = 1 / m,  b_n = 1 / m²   -> +inf
    //   a_n = -1 / m, b_n = 1 / m²   -> -inf
    const IntervalNumber assigned = IntervalNumber(0.0) / IntervalNumber(0.0);
    ASSERT_EQ(assigned, IntervalNumber(-INF, INF));

    const auto quotient = [](double m) {
        const double small = 1.0 / m;
        const double smaller = 1.0 / (m * m);
        return std::array<double, 2>{{small / smaller, -small / smaller}};
    };

    const double m = kPowerOfTwo;
    for (const double c : {-1000.0, -2.5, 0.0, 0.75, 40.0})
    {
        EXPECT_DOUBLE_EQ((c / m) / (1.0 / m), c);
        EXPECT_TRUE(liesIn(assigned, c));
    }

    // The endpoint witnesses are m and -m: they diverge.
    EXPECT_DOUBLE_EQ(quotient(m)[0], m);
    EXPECT_DOUBLE_EQ(quotient(m)[1], -m);
    EXPECT_GT(quotient(2.0 * m)[0], quotient(m)[0]);
    EXPECT_LT(quotient(2.0 * m)[1], quotient(m)[1]);
    EXPECT_TRUE(liesIn(assigned, quotient(m)[0]));
    EXPECT_TRUE(liesIn(assigned, quotient(m)[1]));
}

TEST(IntervalNumber, LimitSet_InfinityMinusInfinity)
{
    // ∞ - ∞ = [-inf, inf].  Witnesses (Lean: `LtopSubTop_eq`), with x = n + 2:
    //   a_n = x + c,  b_n = x    -> c   (every real c)
    //   a_n = x²,     b_n = x    -> +inf
    //   a_n = x,      b_n = x²   -> -inf
    const IntervalNumber assigned = IntervalNumber(INF) - IntervalNumber(INF);
    ASSERT_EQ(assigned, IntervalNumber(-INF, INF));

    const auto difference = [](double x) {
        return std::array<double, 2>{{x * x - x, x - x * x}};
    };

    const double x = kPowerOfTwo;
    for (const double c : {-1000.0, -2.5, 0.0, 0.75, 40.0})
    {
        EXPECT_DOUBLE_EQ((x + c) - x, c);
        EXPECT_TRUE(liesIn(assigned, c));
    }

    // The endpoint witnesses are x² - x and -(x² - x): they diverge.
    EXPECT_DOUBLE_EQ(difference(x)[0], x * x - x);
    EXPECT_DOUBLE_EQ(difference(x)[1], -(x * x - x));
    EXPECT_GT(difference(2.0 * x)[0], difference(x)[0]);
    EXPECT_LT(difference(2.0 * x)[1], difference(x)[1]);
    EXPECT_TRUE(liesIn(assigned, difference(x)[0]));
    EXPECT_TRUE(liesIn(assigned, difference(x)[1]));
}

TEST(IntervalNumber, LimitSet_InfinityOverInfinity)
{
    // ∞/∞ = [0, +inf].  Witnesses (Lean: `Ldiv_top_top_eq`), with m = n + 1:
    //   a_n = m²,  b_n = m    -> +inf
    //   a_n = m,   b_n = m²   -> 0
    //   a_n = c m, b_n = m    -> c   (c > 0)
    const IntervalNumber assigned = IntervalNumber(INF) / IntervalNumber(INF);
    ASSERT_EQ(assigned, IntervalNumber(0.0, INF));

    const auto quotient = [](double m) {
        return std::array<double, 2>{{(m * m) / m, m / (m * m)}};
    };

    const double m = kPowerOfTwo;
    for (const double c : {0.25, 1.0, 3.25, 1000.0})
    {
        EXPECT_DOUBLE_EQ((c * m) / m, c);
        EXPECT_TRUE(liesIn(assigned, c));
    }

    // The endpoint witnesses are m and 1/m: they diverge and vanish.
    EXPECT_DOUBLE_EQ(quotient(m)[0], m);
    EXPECT_DOUBLE_EQ(quotient(m)[1], 1.0 / m);
    EXPECT_GT(quotient(2.0 * m)[0], quotient(m)[0]);
    EXPECT_LT(quotient(2.0 * m)[1], quotient(m)[1]);
    EXPECT_TRUE(liesIn(assigned, quotient(m)[0]));
    EXPECT_TRUE(liesIn(assigned, quotient(m)[1]));
}

TEST(IntervalNumber, LimitSet_SignReflectedQuotients)
{
    // ∞/(-∞) = [-inf, 0] and (-∞)/∞ = [-inf, 0]: the quotient of sequences
    // diverging with opposite signs is eventually negative, and every value
    // of [-inf, 0] is a limit (Lean: `Ldiv_top_bot_eq`, `Ldiv_bot_top_eq`).
    // (-∞)/(-∞) = [0, +inf] is the sign flip of ∞/∞ (Lean: `Ldiv_bot_bot_eq`).
    // With m = n + 1:
    //   (+inf)/(-inf):  a_n = -c m, b_n = -m  -> c  (c < 0)   a_n = m², b_n = -m  -> -inf
    //                   a_n = m,    b_n = -m² -> 0
    //   (-inf)/(+inf):  a_n = c m,  b_n = m   -> c  (c < 0)   a_n = -m, b_n = m²   -> 0
    //                   a_n = -m²,  b_n = m   -> -inf
    //   (-inf)/(-inf):  a_n = c m,  b_n = -m  -> -c (c < 0)  a_n = -m, b_n = -m²  -> 0
    //                   a_n = -m², b_n = -m  -> +inf
    const IntervalNumber assigned = IntervalNumber(INF) / IntervalNumber(-INF);
    const IntervalNumber assigned_flip = IntervalNumber(-INF) / IntervalNumber(INF);
    const IntervalNumber assigned_same_sign = IntervalNumber(-INF) / IntervalNumber(-INF);
    ASSERT_EQ(assigned, IntervalNumber(-INF, 0.0));
    ASSERT_EQ(assigned_flip, IntervalNumber(-INF, 0.0));
    ASSERT_EQ(assigned_same_sign, IntervalNumber(0.0, INF));

    const double m = kPowerOfTwo;
    for (const double c : {-1000.0, -3.25, -1.0, -0.5})
    {
        EXPECT_DOUBLE_EQ((-c * m) / (-m), c);
        EXPECT_TRUE(liesIn(assigned, c));
        EXPECT_FALSE(liesIn(assigned_same_sign, c));

        EXPECT_DOUBLE_EQ((c * m) / m, c);
        EXPECT_TRUE(liesIn(assigned_flip, c));

        EXPECT_DOUBLE_EQ((c * m) / (-m), -c);
        EXPECT_TRUE(liesIn(assigned_same_sign, -c));
        EXPECT_FALSE(liesIn(assigned, -c));
    }

    EXPECT_DOUBLE_EQ((m * m) / (-m), -m);
    EXPECT_DOUBLE_EQ(m / (-(m * m)), -(1.0 / m));
    EXPECT_TRUE(liesIn(assigned, -m));
    EXPECT_TRUE(liesIn(assigned, -(1.0 / m)));

    EXPECT_DOUBLE_EQ((-m) / (m * m), -(1.0 / m));
    EXPECT_TRUE(liesIn(assigned_flip, -(1.0 / m)));

    EXPECT_DOUBLE_EQ((-(m * m)) / (-m), m);
    EXPECT_TRUE(liesIn(assigned_same_sign, m));
}

TEST(IntervalNumber, LimitSet_ZeroPowZero)
{
    // 0^0 = [0, +inf].  Witnesses (Lean: `Lpow_zero_zero_eq`), with x = n + 2:
    //   a_n = 1/x,  b_n = 1/√(log x)      -> exp(-√(log x)) -> 0
    //   a_n = 1/x,  b_n = -1/√(log x)     -> exp(+√(log x)) -> +inf
    //   a_n = 1/x,  b_n = -log(c)/log(x)  -> c              (c > 0)
    // a_n -> 0 and b_n -> 0 in each case.
    const IntervalNumber assigned = IntervalNumber(0.0).pow(IntervalNumber(0.0));
    ASSERT_EQ(assigned, IntervalNumber(0.0, INF));

    const auto witness = [](double x, double c) {
        const double base = 1.0 / x;
        const double exponent = 1.0 / std::sqrt(std::log(x));
        return std::array<double, 3>{{std::pow(base, exponent),
                                      std::pow(base, -exponent),
                                      std::pow(base, -std::log(c) / std::log(x))}};
    };

    for (const double c : {0.25, 1.0, 2.5, 1000.0})
    {
        const double value = witness(1.0e12, c)[2];
        EXPECT_NEAR(value, c, c * 1.0e-9);
        EXPECT_TRUE(liesIn(assigned, value));
    }

    // The endpoint witnesses are exp(-√(log x)), which decreases, and
    // exp(+√(log x)), which grows.
    const auto near = witness(1.0e12, 1.0);
    const auto far = witness(1.0e13, 1.0);
    const double sqrt_log_near = std::sqrt(std::log(1.0e12));
    const double sqrt_log_far = std::sqrt(std::log(1.0e13));
    EXPECT_NEAR(near[0], std::exp(-sqrt_log_near), std::exp(-sqrt_log_near) * 1.0e-9);
    EXPECT_NEAR(near[1], std::exp(sqrt_log_near), std::exp(sqrt_log_near) * 1.0e-9);
    EXPECT_LT(far[0], near[0]);
    EXPECT_GT(far[1], near[1]);
    EXPECT_TRUE(liesIn(assigned, near[0]));
    EXPECT_TRUE(liesIn(assigned, far[1]));
}

TEST(IntervalNumber, LimitSet_InfinityPowZero)
{
    // ∞^0 = [0, +inf].  Witnesses (Lean: `Lpow_top_zero_eq`), with x = n + 2:
    //   a_n = x,  b_n = 1/√(log x)      -> exp(+√(log x)) -> +inf
    //   a_n = x,  b_n = -1/√(log x)     -> exp(-√(log x)) -> 0
    //   a_n = x,  b_n = log(c)/log(x)   -> c              (c > 0)
    // a_n -> +inf and b_n -> 0 in each case.
    const IntervalNumber assigned = IntervalNumber(INF).pow(IntervalNumber(0.0));
    ASSERT_EQ(assigned, IntervalNumber(0.0, INF));

    const auto witness = [](double x, double c) {
        const double exponent = 1.0 / std::sqrt(std::log(x));
        return std::array<double, 3>{{std::pow(x, exponent),
                                      std::pow(x, -exponent),
                                      std::pow(x, std::log(c) / std::log(x))}};
    };

    for (const double c : {0.25, 1.0, 2.5, 1000.0})
    {
        const double value = witness(1.0e12, c)[2];
        EXPECT_NEAR(value, c, c * 1.0e-9);
        EXPECT_TRUE(liesIn(assigned, value));
    }

    // The endpoint witnesses are exp(+√(log x)), which grows, and
    // exp(-√(log x)), which decreases.
    const auto near = witness(1.0e12, 1.0);
    const auto far = witness(1.0e13, 1.0);
    const double sqrt_log_near = std::sqrt(std::log(1.0e12));
    const double sqrt_log_far = std::sqrt(std::log(1.0e13));
    EXPECT_NEAR(near[0], std::exp(sqrt_log_near), std::exp(sqrt_log_near) * 1.0e-9);
    EXPECT_NEAR(near[1], std::exp(-sqrt_log_near), std::exp(-sqrt_log_near) * 1.0e-9);
    EXPECT_GT(far[0], near[0]);
    EXPECT_LT(far[1], near[1]);
    EXPECT_TRUE(liesIn(assigned, near[1]));
    EXPECT_TRUE(liesIn(assigned, far[0]));
}

TEST(IntervalNumber, LimitSet_NegativeInfinityPowZero)
{
    // (-inf)^0 = [1, 1].  A real power of a negative base has an integer
    // exponent, and an integer exponent tending to 0 is 0 from some index on,
    // so every fitting sequence is eventually a_n^0 = 1 (Lean:
    // `LpowInt_bot_zero_eq`): the form is not indeterminate.  Witness with
    // a_n = -(n + 1) and the integer sequence m_n = 0:
    const IntervalNumber assigned = IntervalNumber(-INF).pow(IntervalNumber(0.0));
    ASSERT_EQ(assigned, IntervalNumber(1.0));

    const double m = kPowerOfTwo;
    EXPECT_DOUBLE_EQ(std::pow(-(m + 1.0), 0.0), 1.0);
    EXPECT_TRUE(liesIn(assigned, 1.0));

    // No other value is a limit, and none is assigned.
    EXPECT_FALSE(liesIn(assigned, 0.0));
    EXPECT_FALSE(liesIn(assigned, 2.0));
    EXPECT_EQ(assigned.getX0(), assigned.getX1());
}

TEST(IntervalNumber, LimitSet_OnePowInfinity)
{
    // 1^∞ = [0, +inf].  Witnesses (Lean: `Lpow_one_top_eq`), with m = n + 1:
    //   a_n = 1 + 1/√m,     b_n = m²  -> +inf   (a_n^b_n >= 1 + m, Bernoulli)
    //   a_n = 1 - 1/√m,     b_n = m²  -> 0      (a_n^b_n <= exp(-m))
    //   a_n = 1 + log(c)/m, b_n = m   -> c      (c > 0, compound interest)
    // a_n -> 1 in each case.
    const IntervalNumber assigned = IntervalNumber(1.0).pow(IntervalNumber(INF));
    ASSERT_EQ(assigned, IntervalNumber(0.0, INF));

    const auto witness = [](double m, double c) {
        return std::array<double, 3>{{std::pow(1.0 + 1.0 / std::sqrt(m), m * m),
                                      std::pow(1.0 - 1.0 / std::sqrt(m), m * m),
                                      std::pow(1.0 + std::log(c) / m, m)}};
    };

    const double m = kPowerOfTwo;
    for (const double c : {0.25, 1.0, 2.5, 1000.0})
    {
        const double value = witness(m, c)[2];
        EXPECT_NEAR(value, c, c * 1.0e-6);
        EXPECT_TRUE(liesIn(assigned, value));
    }

    // At a moderate index both endpoint witnesses are finite: for m = 64,
    // (1 + 1/8)^4096 >= 1 + 4096/8 by Bernoulli's inequality, and
    // (1 - 1/8)^4096 <= exp(-64).
    const auto near = witness(64.0, 1.0);
    EXPECT_GT(near[0], 513.0);
    EXPECT_LT(near[1], std::exp(-64.0));
    EXPECT_GT(near[1], 0.0);

    // They diverge to +inf and converge to 0.
    const auto far = witness(225.0, 1.0);
    EXPECT_GT(far[0], near[0]);
    EXPECT_LT(far[1], near[1]);
    const auto huge = witness(m, 1.0);
    EXPECT_EQ(huge[0], INF);
    EXPECT_EQ(huge[1], 0.0);
    EXPECT_TRUE(liesIn(assigned, huge[0]));
    EXPECT_TRUE(liesIn(assigned, huge[1]));
}

TEST(IntervalNumber, LimitSet_OnePowNegativeInfinity)
{
    // 1^(-∞) = [0, +inf]: the witnesses of 1^∞ with the exponent negated
    // (Lean: `Lpow_one_neg_top_eq`), with m = n + 1:
    //   a_n = 1 - 1/√m,     b_n = -m²  -> +inf
    //   a_n = 1 + 1/√m,     b_n = -m²  -> 0
    //   a_n = 1 + log(c)/m, b_n = -m   -> 1/c   (c > 0)
    const IntervalNumber assigned = IntervalNumber(1.0).pow(IntervalNumber(-INF));
    ASSERT_EQ(assigned, IntervalNumber(0.0, INF));

    const auto witness = [](double m, double c) {
        return std::array<double, 3>{{std::pow(1.0 - 1.0 / std::sqrt(m), -(m * m)),
                                      std::pow(1.0 + 1.0 / std::sqrt(m), -(m * m)),
                                      std::pow(1.0 + std::log(c) / m, -m)}};
    };

    const double m = kPowerOfTwo;
    for (const double c : {0.25, 1.0, 2.5, 1000.0})
    {
        const double value = witness(m, c)[2];
        EXPECT_NEAR(value, 1.0 / c, (1.0 / c) * 1.0e-6);
        EXPECT_TRUE(liesIn(assigned, value));
    }

    // The endpoint witnesses are the reciprocals of those of 1^∞: for m = 64,
    // (1 - 1/8)^(-4096) >= exp(64) and (1 + 1/8)^(-4096) <= 1/513.
    const auto near = witness(64.0, 1.0);
    const auto far = witness(225.0, 1.0);
    EXPECT_GT(near[0], std::exp(64.0));
    EXPECT_LT(near[1], 1.0 / 513.0);
    EXPECT_GT(near[1], 0.0);
    EXPECT_GT(far[0], near[0]);
    EXPECT_LT(far[1], near[1]);
    const auto huge = witness(m, 1.0);
    EXPECT_EQ(huge[0], INF);
    EXPECT_EQ(huge[1], 0.0);
    EXPECT_TRUE(liesIn(assigned, huge[0]));
    EXPECT_TRUE(liesIn(assigned, huge[1]));
}

// =====================================================================
// Soundness (paper Theorem 6.2; lean/IntervalNumbers/Soundness.lean). Lean
// proves that for every expression over interval numbers the real value
// of a real choice in the leaves lies in the interval value, whenever both
// are defined, and that a limit of such real values lies in it too. The
// tests below check the implementation against that statement: the
// operations exhaustively on the grid, and composite expressions on
// deterministic random trees. They are finite conformance checks, not
// proofs.
// =====================================================================

namespace
{

struct Node
{
    enum Op { LEAF, ADD, SUB, MUL, DIV, ABS, POW };
    Op op{LEAF};
    IntervalNumber leaf{};   // the leaf interval (LEAF)
    double point{0.0};       // a real point of the leaf (LEAF)
    std::size_t left{0u};    // index of the left operand
    std::size_t right{0u};   // index of the right operand
};

// A linear congruential generator: the trees below are random, and repeatable.
std::uint32_t nextRandom(std::uint32_t& state)
{
    state = state * 1664525u + 1013904223u;
    return state;
}

// Appends a random expression tree of depth at most `depth` to `nodes`; returns its index.
std::size_t buildTree(std::vector<Node>& nodes, std::uint32_t& state, int depth)
{
    Node node;
    node.op = static_cast<Node::Op>(depth <= 0 ? 0u : nextRandom(state) % 7u);
    if (node.op == Node::LEAF)
    {
        const std::vector<IntervalNumber>& intervals = gridIntervals();
        std::vector<double> points;
        do
        {
            node.leaf = intervals[nextRandom(state) % intervals.size()];
            for (double x : kGrid)
            {
                if (std::isfinite(x) && node.leaf.getX0() <= x && x <= node.leaf.getX1())
                {
                    points.push_back(x);
                }
            }
        } while (points.empty());
        node.point = points[nextRandom(state) % points.size()];
    }
    else if (node.op == Node::ABS)
    {
        node.left = buildTree(nodes, state, depth - 1);
    }
    else
    {
        node.left = buildTree(nodes, state, depth - 1);
        node.right = buildTree(nodes, state, depth - 1);
    }
    nodes.push_back(node);
    return nodes.size() - 1u;
}

// The interval evaluation: NaN exactly when a power lies outside the admissible domain.
IntervalNumber evalInterval(const std::vector<Node>& nodes, std::size_t i)
{
    const Node& n = nodes[i];
    switch (n.op)
    {
        case Node::LEAF: return n.leaf;
        case Node::ADD: return evalInterval(nodes, n.left) + evalInterval(nodes, n.right);
        case Node::SUB: return evalInterval(nodes, n.left) - evalInterval(nodes, n.right);
        case Node::MUL: return evalInterval(nodes, n.left) * evalInterval(nodes, n.right);
        case Node::DIV: return evalInterval(nodes, n.left) / evalInterval(nodes, n.right);
        case Node::ABS: return abs(evalInterval(nodes, n.left));
        case Node::POW: return evalInterval(nodes, n.left).pow(evalInterval(nodes, n.right));
    }
    return IntervalNumber(QUIET_NAN);
}

// The real evaluation: false on a division by 0, on an undefined power (the table of defined
// powers at real points) and when a value is not finite.
bool evalReal(const std::vector<Node>& nodes, std::size_t i, double& value)
{
    const Node& n = nodes[i];
    double a = 0.0;
    double b = 0.0;
    switch (n.op)
    {
        case Node::LEAF:
            value = n.point;
            return true;
        case Node::ADD:
            return evalReal(nodes, n.left, a) && evalReal(nodes, n.right, b) &&
                   std::isfinite(value = a + b);
        case Node::SUB:
            return evalReal(nodes, n.left, a) && evalReal(nodes, n.right, b) &&
                   std::isfinite(value = a - b);
        case Node::MUL:
            return evalReal(nodes, n.left, a) && evalReal(nodes, n.right, b) &&
                   std::isfinite(value = a * b);
        case Node::DIV:
            return evalReal(nodes, n.left, a) && evalReal(nodes, n.right, b) && b != 0.0 &&
                   std::isfinite(value = a / b);
        case Node::ABS:
            return evalReal(nodes, n.left, a) && std::isfinite(value = std::abs(a));
        case Node::POW:
            return evalReal(nodes, n.left, a) && evalReal(nodes, n.right, b) &&
                   pointPowerDefined(a, b) && std::isfinite(value = std::pow(a, b));
    }
    return false;
}

} // namespace

TEST(IntervalNumber, Soundness_OperationsContainTheRealResults)
{
    // For all 784 pairs of grid intervals and all finite grid points x of I and y of J:
    // x + y in I + J, x - y in I - J, x * y in I * J, x / y in I / J for y != 0, and
    // x ^ y in I ^ J wherever the power is defined; |x| in |I| for every finite grid point x.
    // There are 70 finite grid points over all grid intervals, hence 70 * 70 = 4900 pairs (x, y).
    std::size_t sums = 0u;
    std::size_t quotients = 0u;
    std::size_t powers = 0u;
    std::size_t absoluteValues = 0u;
    for (const auto& a : gridIntervals())
    {
        const IntervalNumber absA = abs(a);
        for (double x : kGrid)
        {
            if (std::isfinite(x) && a.getX0() <= x && x <= a.getX1())
            {
                EXPECT_TRUE(liesIn(absA, std::abs(x))) << x << " in |" << a.toString() << "|";
                ++absoluteValues;
            }
        }
        for (const auto& b : gridIntervals())
        {
            const IntervalNumber quotient = a / b;
            const IntervalNumber power = a.pow(b);
            for (double x : kGrid)
            {
                if (!(std::isfinite(x) && a.getX0() <= x && x <= a.getX1()))
                {
                    continue;
                }
                for (double y : kGrid)
                {
                    if (!(std::isfinite(y) && b.getX0() <= y && y <= b.getX1()))
                    {
                        continue;
                    }
                    EXPECT_TRUE(liesIn(a + b, x + y)) << x << " + " << y;
                    EXPECT_TRUE(liesIn(a - b, x - y)) << x << " - " << y;
                    EXPECT_TRUE(liesIn(a * b, x * y)) << x << " * " << y;
                    ++sums;
                    if (y != 0.0)
                    {
                        EXPECT_TRUE(liesIn(quotient, x / y)) << x << " / " << y;
                        ++quotients;
                    }
                    if (!power.isNaN() && pointPowerDefined(x, y))
                    {
                        EXPECT_TRUE(liesIn(power, std::pow(x, y))) << x << " ^ " << y;
                        ++powers;
                    }
                }
            }
        }
    }
    EXPECT_EQ(sums, 4900u);
    EXPECT_EQ(absoluteValues, 70u);
    EXPECT_EQ(quotients, 3780u);   // y != 0: 70 * 54 finite nonzero grid points over all intervals
    EXPECT_EQ(powers, 810u);       // admissible pair and defined point power
}

TEST(IntervalNumber, Soundness_RandomExpressionsContainTheirRealValues)
{
    // 4000 deterministic random expression trees of depth at most 4. Whenever the interval
    // evaluation and the real evaluation are both defined, the real value lies in the interval
    // value (paper Theorem 6.2).
    std::uint32_t state = 20261129u;
    std::size_t compared = 0u;
    std::size_t undefinedInterval = 0u;
    std::size_t undefinedReal = 0u;
    for (int run = 0; run < 4000; ++run)
    {
        std::vector<Node> nodes;
        const std::size_t root = buildTree(nodes, state, 4);
        const IntervalNumber value = evalInterval(nodes, root);
        double real = 0.0;
        const bool defined = evalReal(nodes, root, real);
        if (value.isNaN())
        {
            // A power outside its admissible domain: the interval value is undefined, and the
            // theorem says nothing (the real evaluation may or may not be defined).
            ++undefinedInterval;
            continue;
        }
        if (!defined)
        {
            ++undefinedReal;
            continue;
        }
        EXPECT_TRUE(liesIn(value, real)) << "run " << run << ": " << real << " in " << value.toString();
        ++compared;
    }
    EXPECT_GT(compared, 1000u);
    EXPECT_GT(undefinedInterval, 0u);
}

// =====================================================================
// Corner formula of the power, and associativity of multiplication
// (lean/IntervalNumbers/PowAttainment.lean, lean/IntervalNumbers/Assoc.lean).
// Lean proves that, on the admissible domain, I ^ E is the hull of the values
// of the value map at the critical pairs (a critical base, an endpoint of I
// or 0 when 0 lies in I, paired with a critical exponent), and that
// multiplication is associative on every triple in which no factor contains
// 0 (Proposition 5.11) and on every triple of bounded interval numbers. The
// tests below compare the implementation with those statements on the grid.
// They are finite conformance checks, not proofs.
// =====================================================================

namespace
{

// The value map of the power at a point pair (paper Def. 4.7), written out
// independently of `IntervalNumber::pow`: the point interval of x^y, the
// interval [0, inf] at an indeterminate-form point, and NaN where x^y is
// undefined.
IntervalNumber pointPowerValue(double x, double y)
{
    if (!pointPowerDefined(x, y))
    {
        return IntervalNumber(QUIET_NAN);
    }
    if ((x == 0.0 && y == 0.0) || (x == 1.0 && (y == INF || y == -INF)) ||
        (x == INF && y == 0.0))
    {
        return IntervalNumber(0.0, INF);
    }
    return IntervalNumber(std::pow(x, y));
}

// True when 0 lies strictly inside the interval.
bool containsZeroInside(const IntervalNumber& interval)
{
    return interval.getX0() < 0.0 && 0.0 < interval.getX1();
}

} // namespace

TEST(IntervalNumber, Power_IsTheHullOfTheValuesAtTheCriticalPairs)
{
    std::size_t compared = 0u;
    std::size_t withInteriorCriticalPoint = 0u;
    std::size_t largerThanTheFourCorners = 0u;
    for (const IntervalNumber& base : gridIntervals())
    {
        for (const IntervalNumber& exponent : gridIntervals())
        {
            const IntervalNumber value = base.pow(exponent);
            if (!sampledPairAdmissible(base, exponent))
            {
                EXPECT_TRUE(value.isNaN()) << base.toString() << " ^ " << exponent.toString();
                continue;
            }

            // The critical bases and exponents: the endpoints, and 0 when it
            // lies in the interval.
            std::vector<double> xs{base.getX0(), base.getX1()};
            std::vector<double> ys{exponent.getX0(), exponent.getX1()};
            if (base.getX0() <= 0.0 && 0.0 <= base.getX1())
            {
                xs.push_back(0.0);
            }
            if (exponent.getX0() <= 0.0 && 0.0 <= exponent.getX1())
            {
                ys.push_back(0.0);
            }

            // The hull of the values at all critical pairs, and the hull of
            // the four corner values alone.
            IntervalNumber expected;
            IntervalNumber cornersOnly;
            std::size_t seen = 0u;
            for (double x : xs)
            {
                for (double y : ys)
                {
                    const IntervalNumber v = pointPowerValue(x, y);
                    // On the admissible domain every point of I x E has a value.
                    ASSERT_FALSE(v.isNaN()) << x << " ^ " << y;
                    expected = (seen == 0u) ? v : expected.join(v);
                    if (x != 0.0 || base.getX0() == 0.0 || base.getX1() == 0.0)
                    {
                        if (y != 0.0 || exponent.getX0() == 0.0 || exponent.getX1() == 0.0)
                        {
                            cornersOnly = (seen == 0u) ? v : cornersOnly.join(v);
                        }
                    }
                    ++seen;
                }
            }
            EXPECT_TRUE(sameInterval(value, expected))
                << base.toString() << " ^ " << exponent.toString() << ": implementation "
                << value.toString() << ", critical pairs " << expected.toString();
            if (!sameInterval(expected, cornersOnly))
            {
                ++largerThanTheFourCorners;
            }
            if (containsZeroInside(base) || containsZeroInside(exponent))
            {
                ++withInteriorCriticalPoint;
            }
            ++compared;
        }
    }

    // The 274 admissible pairs of the grid (see the test above).
    EXPECT_EQ(compared, 274u);
    // Pairs in which 0 is a critical point inside an interval, and pairs
    // whose value is larger than the hull of the four corners: the critical
    // points are needed.
    EXPECT_GT(withInteriorCriticalPoint, 0u);
    EXPECT_GT(largerThanTheFourCorners, 0u);
}

TEST(IntervalNumber, Formalization_MultiplicationIsAssociativeWhenNoFactorContainsZero)
{
    const auto avoidsZero = [](const IntervalNumber& interval) {
        return interval.getX1() < 0.0 || 0.0 < interval.getX0();
    };

    std::size_t triples = 0u;
    for (const IntervalNumber& a : gridIntervals())
    {
        for (const IntervalNumber& b : gridIntervals())
        {
            for (const IntervalNumber& c : gridIntervals())
            {
                if (!avoidsZero(a) || !avoidsZero(b) || !avoidsZero(c))
                {
                    continue;
                }
                EXPECT_TRUE(sameInterval((a * b) * c, a * (b * c)))
                    << "(" << a.toString() << " * " << b.toString() << ") * " << c.toString()
                    << " versus " << a.toString() << " * (" << b.toString() << " * "
                    << c.toString() << ")";
                ++triples;
            }
        }
    }

    // 12 of the 28 grid intervals do not contain 0, and 12^3 = 1728.
    EXPECT_EQ(triples, 1728u);
}

TEST(IntervalNumber, Formalization_MultiplicationIsAssociativeOnBoundedIntervalNumbers)
{
    // Lean: `mul_assoc_of_bounded` (lean/IntervalNumbers/Assoc.lean; paper §5.4, the paragraph
    // on bounded interval numbers): (a * b) * c = a * (b * c) when a, b and c have finite
    // endpoints, whether or not they contain 0. Together with Proposition 5.11
    // (`mul_assoc_of_notMem_zero`): a triple that is not associative has a factor that contains
    // 0 and a factor that is unbounded.
    const auto isBounded = [](const IntervalNumber& interval) {
        return std::isfinite(interval.getX0()) && std::isfinite(interval.getX1());
    };
    const auto hasZero = [](const IntervalNumber& interval) {
        return interval.getX0() <= 0.0 && 0.0 <= interval.getX1();
    };

    std::size_t triples = 0u;
    std::size_t boundedTriples = 0u;
    std::size_t notAssociative = 0u;
    for (const IntervalNumber& a : gridIntervals())
    {
        for (const IntervalNumber& b : gridIntervals())
        {
            for (const IntervalNumber& c : gridIntervals())
            {
                const bool allBounded = isBounded(a) && isBounded(b) && isBounded(c);
                const bool associative = sameInterval((a * b) * c, a * (b * c));
                if (allBounded)
                {
                    EXPECT_TRUE(associative)
                        << "(" << a.toString() << " * " << b.toString() << ") * " << c.toString();
                    ++boundedTriples;
                }
                if (!associative)
                {
                    EXPECT_TRUE(hasZero(a) || hasZero(b) || hasZero(c))
                        << "(" << a.toString() << " * " << b.toString() << ") * " << c.toString();
                    EXPECT_FALSE(allBounded)
                        << "(" << a.toString() << " * " << b.toString() << ") * " << c.toString();
                    ++notAssociative;
                }
                ++triples;
            }
        }
    }

    // 15 of the 28 grid intervals are bounded, and 15^3 = 3375.
    EXPECT_EQ(triples, 21952u);
    EXPECT_EQ(boundedTriples, 3375u);
    // 1580 of the 28^3 = 21952 triples are not associative; the counterexample of
    // Proposition 5.5 is one of them. The number is an exact count on integers and infinities;
    // an independent evaluation of Definition 4.1 gives the same.
    EXPECT_EQ(notAssociative, 1580u);
}

// Associativity is decided by signs (paper Proposition 5.13; lean/IntervalNumbers/AssocSign.lean).
// The sign of an interval number is the interval number of the signs of its endpoints, where the
// sign of an extended real is -inf, -1, 0, 1 or +inf. It is a homomorphism for the product
// (`sgnI_mul`), and a triple is associative exactly when the triple of its signs is
// (`mul_assoc_iff_sgnI`). So the question is one about the 15 interval numbers with endpoints in
// {-inf, -1, 0, 1, +inf}, which are grid intervals.

TEST(IntervalNumber, Formalization_AssociativityIsDecidedByTheSignsOfTheEndpoints)
{
    // sigma(a * b) = sigma(a) * sigma(b) for all 784 pairs of grid interval numbers.
    std::size_t pairs = 0u;
    for (const IntervalNumber& a : gridIntervals())
    {
        for (const IntervalNumber& b : gridIntervals())
        {
            EXPECT_EQ(signOf(a * b), signOf(a) * signOf(b)) << a.toString() << " * " << b.toString();
            ++pairs;
        }
    }
    EXPECT_EQ(pairs, 784u);

    // A triple is associative exactly when the triple of its signs is: all 21952 grid triples.
    std::size_t triples = 0u;
    for (const IntervalNumber& a : gridIntervals())
    {
        for (const IntervalNumber& b : gridIntervals())
        {
            for (const IntervalNumber& c : gridIntervals())
            {
                const IntervalNumber sa = signOf(a);
                const IntervalNumber sb = signOf(b);
                const IntervalNumber sc = signOf(c);
                EXPECT_EQ(sameInterval((a * b) * c, a * (b * c)), sameInterval((sa * sb) * sc, sa * (sb * sc)))
                    << "(" << a.toString() << " * " << b.toString() << ") * " << c.toString();
                ++triples;
            }
        }
    }
    EXPECT_EQ(triples, 21952u);

    // The grid intervals that are their own signs: the 15 interval numbers with endpoints in
    // {-inf, -1, 0, 1, +inf}. Of their 15^3 = 3375 triples, 326 are not associative, and each of
    // these has a factor with an endpoint 0 and an unbounded factor. 6 of the 15 do not contain
    // 0 and 6 are bounded; their triples are associative (Proposition 5.11 and the bounded
    // case), and so are those of the 10 signs no endpoint of which is 0
    // (`mul_assoc_of_endpointsNeZero`).
    const auto isBounded = [](const IntervalNumber& interval) {
        return std::isfinite(interval.getX0()) && std::isfinite(interval.getX1());
    };
    const auto hasZero = [](const IntervalNumber& interval) {
        return interval.getX0() <= 0.0 && 0.0 <= interval.getX1();
    };
    const auto hasZeroEndpoint = [](const IntervalNumber& interval) {
        return interval.getX0() == 0.0 || interval.getX1() == 0.0;
    };
    std::vector<IntervalNumber> signs;
    std::size_t withoutZero = 0u;
    std::size_t withoutZeroEndpoint = 0u;
    std::size_t bounded = 0u;
    for (const IntervalNumber& a : gridIntervals())
    {
        if (signOf(a) == a)
        {
            signs.push_back(a);
            withoutZero += hasZero(a) ? 0u : 1u;
            withoutZeroEndpoint += hasZeroEndpoint(a) ? 0u : 1u;
            bounded += isBounded(a) ? 1u : 0u;
        }
    }
    EXPECT_EQ(signs.size(), 15u);
    EXPECT_EQ(withoutZero, 6u);
    EXPECT_EQ(withoutZeroEndpoint, 10u);
    EXPECT_EQ(bounded, 6u);
    std::size_t signTriples = 0u;
    std::size_t notAssociative = 0u;
    for (const IntervalNumber& a : signs)
    {
        for (const IntervalNumber& b : signs)
        {
            for (const IntervalNumber& c : signs)
            {
                if (!sameInterval((a * b) * c, a * (b * c)))
                {
                    EXPECT_TRUE(hasZeroEndpoint(a) || hasZeroEndpoint(b) || hasZeroEndpoint(c))
                        << "(" << a.toString() << " * " << b.toString() << ") * " << c.toString();
                    EXPECT_FALSE(isBounded(a) && isBounded(b) && isBounded(c))
                        << "(" << a.toString() << " * " << b.toString() << ") * " << c.toString();
                    ++notAssociative;
                }
                ++signTriples;
            }
        }
    }
    EXPECT_EQ(signTriples, 3375u);
    EXPECT_EQ(notAssociative, 326u);
}

TEST(IntervalNumber, Formalization_SevenMaximalAssociativeFamiliesOfSigns)
{
    // By Proposition 5.13 (`mul_assoc_iff_of_sgnI_eq`) a family of interval numbers is
    // associative exactly when the set of its signs is. So the maximal families on which
    // multiplication is associative are the families of the interval numbers whose signs lie in
    // a maximal associative set of signs. This test enumerates the 2^15 sets of signs.
    std::vector<IntervalNumber> signs;
    for (const IntervalNumber& a : gridIntervals())
    {
        if (signOf(a) == a)
        {
            signs.push_back(a);
        }
    }
    ASSERT_EQ(signs.size(), 15u);
    const std::size_t n = signs.size();

    std::vector<char> associative(n * n * n);
    for (std::size_t i = 0u; i < n; ++i)
    {
        for (std::size_t j = 0u; j < n; ++j)
        {
            for (std::size_t k = 0u; k < n; ++k)
            {
                associative[(i * n + j) * n + k] =
                    sameInterval((signs[i] * signs[j]) * signs[k], signs[i] * (signs[j] * signs[k])) ? 1 : 0;
            }
        }
    }
    const auto isAssociativeSet = [&](std::uint32_t mask) {
        for (std::size_t i = 0u; i < n; ++i)
        {
            for (std::size_t j = 0u; j < n; ++j)
            {
                for (std::size_t k = 0u; k < n; ++k)
                {
                    if (((mask >> i) & 1u) != 0u && ((mask >> j) & 1u) != 0u && ((mask >> k) & 1u) != 0u &&
                        associative[(i * n + j) * n + k] == 0)
                    {
                        return false;
                    }
                }
            }
        }
        return true;
    };
    const std::uint32_t all = (std::uint32_t{1} << n) - 1u;
    std::vector<char> good(std::size_t{1} << n, 0);
    std::size_t associativeSets = 0u;
    for (std::uint32_t mask = 1u; mask <= all; ++mask)
    {
        good[mask] = isAssociativeSet(mask) ? 1 : 0;
        associativeSets += good[mask] != 0 ? 1u : 0u;
    }
    // Every single sign is associative with itself, and 2719 nonempty sets of signs are.
    EXPECT_EQ(associativeSets, 2719u);

    std::vector<std::uint32_t> maximal;
    for (std::uint32_t mask = 1u; mask <= all; ++mask)
    {
        if (good[mask] == 0)
        {
            continue;
        }
        bool isMaximal = true;
        for (std::size_t i = 0u; i < n && isMaximal; ++i)
        {
            if (((mask >> i) & 1u) == 0u && good[mask | (std::uint32_t{1} << i)] != 0)
            {
                isMaximal = false;
            }
        }
        if (isMaximal)
        {
            maximal.push_back(mask);
        }
    }
    // Seven maximal associative sets of signs, with 10, 10, 10, 9, 7, 7 and 7 elements.
    ASSERT_EQ(maximal.size(), 7u);
    std::multiset<int> sizes;
    for (std::uint32_t mask : maximal)
    {
        sizes.insert(std::popcount(mask));
    }
    EXPECT_EQ(sizes, (std::multiset<int>{7, 7, 7, 9, 10, 10, 10}));

    const auto maskOf = [&](bool (*belongs)(const IntervalNumber&)) {
        std::uint32_t mask = 0u;
        for (std::size_t i = 0u; i < n; ++i)
        {
            if (belongs(signs[i]))
            {
                mask |= std::uint32_t{1} << i;
            }
        }
        return mask;
    };
    const auto maximalSetsContaining = [&](std::uint32_t mask) {
        std::vector<std::uint32_t> result;
        for (std::uint32_t m : maximal)
        {
            if ((m & mask) == mask)
            {
                result.push_back(m);
            }
        }
        return result;
    };
    // A set of signs is closed if it contains the product of every two of its elements; the
    // product of two signs is a sign (`sgnI_mul`).
    const auto isClosed = [&](std::uint32_t mask) {
        for (std::size_t i = 0u; i < n; ++i)
        {
            for (std::size_t j = 0u; j < n; ++j)
            {
                if (((mask >> i) & 1u) == 0u || ((mask >> j) & 1u) == 0u)
                {
                    continue;
                }
                const IntervalNumber product = signs[i] * signs[j];
                bool found = false;
                for (std::size_t k = 0u; k < n; ++k)
                {
                    found = found || (((mask >> k) & 1u) != 0u && sameInterval(product, signs[k]));
                }
                if (!found)
                {
                    return false;
                }
            }
        }
        return true;
    };
    const std::uint32_t noEndpointZero =
        maskOf([](const IntervalNumber& s) { return s.getX0() != 0.0 && s.getX1() != 0.0; });
    const std::uint32_t withoutZero =
        maskOf([](const IntervalNumber& s) { return s.getX1() < 0.0 || 0.0 < s.getX0(); });
    const std::uint32_t bounded =
        maskOf([](const IntervalNumber& s) { return std::isfinite(s.getX0()) && std::isfinite(s.getX1()); });
    const std::uint32_t boundedOrFull = maskOf([](const IntervalNumber& s) {
        const bool isBounded = std::isfinite(s.getX0()) && std::isfinite(s.getX1());
        return isBounded || (s.getX0() == -INF && s.getX1() == INF);
    });
    const std::uint32_t nonnegative = maskOf([](const IntervalNumber& s) { return 0.0 <= s.getX0(); });
    const std::uint32_t nonnegativeOrFromMinusInfinity = maskOf([](const IntervalNumber& s) {
        return 0.0 <= s.getX0() || (s.getX0() == -INF && 0.0 <= s.getX1());
    });

    // The interval numbers no endpoint of which is 0: 10 signs, a maximal associative set that is
    // closed under the product (`mul_assoc_of_endpointsNeZero`, `endpointsNeZero_mul`). It
    // contains the 6 signs that do not contain 0 (Proposition 5.11), and is the only maximal set
    // that does.
    EXPECT_EQ(std::popcount(noEndpointZero), 10);
    EXPECT_EQ(maximalSetsContaining(withoutZero), (std::vector<std::uint32_t>{noEndpointZero}));
    EXPECT_TRUE(isClosed(noEndpointZero));
    // The bounded interval numbers and the full range [-inf, inf]: 7 signs, closed under the
    // product, the only maximal set that contains the 6 bounded signs.
    EXPECT_EQ(std::popcount(boundedOrFull), 7);
    EXPECT_EQ(maximalSetsContaining(bounded), (std::vector<std::uint32_t>{boundedOrFull}));
    EXPECT_TRUE(isClosed(boundedOrFull));
    // No associative family contains both families of the paper.
    EXPECT_TRUE(maximalSetsContaining(withoutZero | bounded).empty());
    // The interval numbers contained in [0, inf], among them Omega = [0, inf]: 6 signs, an
    // associative set, contained in exactly one maximal set. That set has 9 elements: the 6 and
    // the signs of the interval numbers [-inf, b] with b >= 0. It is closed under the product.
    EXPECT_EQ(std::popcount(nonnegative), 6);
    EXPECT_NE(good[nonnegative], 0);
    EXPECT_EQ(std::popcount(nonnegativeOrFromMinusInfinity), 9);
    EXPECT_EQ(maximalSetsContaining(nonnegative), (std::vector<std::uint32_t>{nonnegativeOrFromMinusInfinity}));
    EXPECT_TRUE(isClosed(nonnegativeOrFromMinusInfinity));
    // The mirror image of that set is not associative: the product of two negative numbers is
    // positive, and the counterexample of Proposition 5.5 consists of 0, -inf and -1.
    const std::uint32_t nonpositive = maskOf([](const IntervalNumber& s) { return s.getX1() <= 0.0; });
    EXPECT_EQ(std::popcount(nonpositive), 6);
    EXPECT_EQ(good[nonpositive], 0);
}

// Negation and multiplication (paper Proposition 5.12; lean/IntervalNumbers/Assoc.lean). Lean
// proves that (-I) * J = -(I * J) when no endpoint of I is 0, or no endpoint of J is infinite
// (`neg_mul_eq`), and that the law fails outside that hypothesis (`neg_mul_ne`): the corner
// (0, -inf) of I * J is fixed when I is negated, and Rule II gives it the value {0, -inf},
// which is not symmetric. For point intervals the failure is the counterexample of
// Proposition 5.5 (`neg_mul_ne_point`). This test pins the boundary; the exhaustive check on the
// grid is the next test.

TEST(IntervalNumber, Formalization_NegationDoesNotCommuteWithMultiplication)
{
    const IntervalNumber zeroToTwo(0.0, 2.0);
    const IntervalNumber minusInfinityToOne(-INF, -1.0);

    // (-[0, 2]) * [-inf, -1] = [-inf, inf]: the corners give -inf, 0, 2 and inf.
    EXPECT_EQ((-zeroToTwo) * minusInfinityToOne, IntervalNumber(-INF, INF));
    // [0, 2] * [-inf, -1] = [-inf, 0], so -([0, 2] * [-inf, -1]) = [0, inf].
    EXPECT_EQ(zeroToTwo * minusInfinityToOne, IntervalNumber(-INF, 0.0));
    EXPECT_EQ(-(zeroToTwo * minusInfinityToOne), IntervalNumber(0.0, INF));
    // The two differ: neither hypothesis of the proposition holds for this pair.
    EXPECT_NE((-zeroToTwo) * minusInfinityToOne, -(zeroToTwo * minusInfinityToOne));

    // The point intervals of Proposition 5.5: (-[0, 0]) * [-inf, -inf] = [-inf, 0] = -Omega and
    // -([0, 0] * [-inf, -inf]) = [0, inf] = Omega. Since -I = -1 * I, these are the bracketings
    // (a * b) * c and a * (b * c) of a = -1, b = 0, c = -inf.
    const IntervalNumber zero{0.0};
    const IntervalNumber minusInfinity{-INF};
    EXPECT_EQ((-zero) * minusInfinity, IntervalNumber(-INF, 0.0));
    EXPECT_EQ(-(zero * minusInfinity), IntervalNumber(0.0, INF));

    // No endpoint of I is 0, and I avoids 0: [-2, -1] * [-inf, -1] = [1, inf], while
    // [1, 2] * [-inf, -1] = [-inf, -1].
    const IntervalNumber minusTwoToMinusOne(-2.0, -1.0);
    EXPECT_EQ(minusTwoToMinusOne * minusInfinityToOne, IntervalNumber(1.0, INF));
    EXPECT_EQ((-minusTwoToMinusOne) * minusInfinityToOne, IntervalNumber(-INF, -1.0));

    // No endpoint of I is 0, although I contains 0: [-2, 4] * [-1, 2] = [-4, 8], while
    // [-4, 2] * [-1, 2] = [-8, 4].
    const IntervalNumber minusTwoToFour(-2.0, 4.0);
    const IntervalNumber minusOneToTwo(-1.0, 2.0);
    EXPECT_EQ(minusTwoToFour * minusOneToTwo, IntervalNumber(-4.0, 8.0));
    EXPECT_EQ((-minusTwoToFour) * minusOneToTwo, IntervalNumber(-8.0, 4.0));

    // No endpoint of J is infinite, although an endpoint of I is 0: (-[0, 2]) * [2, 4] =
    // [-8, 0] and [0, 2] * [2, 4] = [0, 8].
    const IntervalNumber twoToFour(2.0, 4.0);
    EXPECT_EQ((-zeroToTwo) * twoToFour, IntervalNumber(-8.0, 0.0));
    EXPECT_EQ(zeroToTwo * twoToFour, IntervalNumber(0.0, 8.0));
}

TEST(IntervalNumber, Formalization_NegationCommutesWithMultiplicationUnderItsHypothesis)
{
    // The hypothesis of Proposition 5.12 on the grid (lean/IntervalNumbers/Assoc.lean,
    // `neg_mul_eq`): (-a) * b = -(a * b) for every pair of grid interval numbers such that no
    // endpoint of a is 0, or no endpoint of b is infinite. 21 of the 28 grid intervals have no
    // endpoint 0 and 15 are finite, so 21 * 28 + 7 * 15 = 693 of the 784 pairs satisfy it. For
    // the other 91 pairs the law is not claimed (see the test above).
    std::size_t underHypothesis = 0u;
    std::size_t outside = 0u;
    for (const auto& a : gridIntervals())
    {
        for (const auto& b : gridIntervals())
        {
            const bool noZeroEndpoint = a.getX0() != 0.0 && a.getX1() != 0.0;
            const bool finite = std::isfinite(b.getX0()) && std::isfinite(b.getX1());
            if (noZeroEndpoint || finite)
            {
                EXPECT_EQ((-a) * b, -(a * b)) << "(-" << a.toString() << ") * " << b.toString();
                ++underHypothesis;
            }
            else
            {
                ++outside;
            }
        }
    }
    EXPECT_EQ(underHypothesis, 693u);
    EXPECT_EQ(outside, 91u);
}

// Invertible elements (paper Proposition 5.14; lean/IntervalNumbers/Inverses.lean). A product of
// interval numbers is the identity [1, 1] only for the point intervals of a nonzero real and of
// its reciprocal (`mul_eq_point_one_iff`), and a sum is the neutral element [0, 0] only for the
// point intervals of a real and of its negative (`add_eq_point_zero_iff`).

TEST(IntervalNumber, Formalization_OnlyRealPointsAreInvertible)
{
    // The grid values and the points 1/2 and -1/2, so that 2 and -2 have their reciprocals among
    // the values; every product and every sum is exact.
    std::vector<double> values(kGrid.begin(), kGrid.end());
    values.push_back(0.5);
    values.push_back(-0.5);
    std::vector<IntervalNumber> intervals;
    for (double x0 : values)
    {
        for (double x1 : values)
        {
            if (x0 <= x1)
            {
                intervals.emplace_back(x0, x1);
            }
        }
    }

    const IntervalNumber one{1.0};
    const IntervalNumber zero{0.0};
    std::size_t pairs = 0u;
    std::size_t products = 0u;
    std::size_t sums = 0u;
    for (const IntervalNumber& a : intervals)
    {
        for (const IntervalNumber& b : intervals)
        {
            const bool realPoints = a.getX0() == a.getX1() && b.getX0() == b.getX1() &&
                                    std::isfinite(a.getX0()) && std::isfinite(b.getX0());
            const bool inverseForTheProduct = realPoints && a.getX0() * b.getX0() == 1.0;
            const bool inverseForTheSum = realPoints && a.getX0() + b.getX0() == 0.0;
            EXPECT_EQ(a * b == one, inverseForTheProduct) << a.toString() << " * " << b.toString();
            EXPECT_EQ(a + b == zero, inverseForTheSum) << a.toString() << " + " << b.toString();
            products += inverseForTheProduct ? 1u : 0u;
            sums += inverseForTheSum ? 1u : 0u;
            ++pairs;
        }
    }
    // 9 values give 45 interval numbers and 2025 pairs. The product is [1, 1] for the 6 pairs
    // (r, 1/r) with r in {-2, -1, -1/2, 1/2, 1, 2}; the sum is [0, 0] for the 7 pairs (r, -r)
    // with r real.
    EXPECT_EQ(pairs, 2025u);
    EXPECT_EQ(products, 6u);
    EXPECT_EQ(sums, 7u);

    // No infinite point has an inverse, and -I is an additive inverse of I only for a real point.
    EXPECT_EQ(IntervalNumber(INF) * zero, IntervalNumber(0.0, INF));
    EXPECT_EQ(IntervalNumber(INF) + IntervalNumber(-INF), IntervalNumber(-INF, INF));
    EXPECT_EQ(IntervalNumber(0.0, 1.0) + (-IntervalNumber(0.0, 1.0)), IntervalNumber(-1.0, 1.0));
}

// ---------------------------------------------------------------------
// Laws of the absolute value (lean/IntervalNumbers/Algebra.lean, AbsoluteValue.lean).
// ---------------------------------------------------------------------

TEST(IntervalNumber, AbsoluteValue_IsMultiplicativeOnTheGrid)
{
    // |a * b| = |a| * |b| (Lean: `abs_mul`, paper §4.6) for all 784 pairs of grid interval
    // numbers, and in `Conformance_RandomLaws` on random ones; |-a| = |a| (Lean: `abs_neg`).
    std::size_t pairs = 0u;
    for (const auto& a : gridIntervals())
    {
        EXPECT_EQ((-a).abs(), a.abs()) << "|(-" << a.toString() << ")|";
        for (const auto& b : gridIntervals())
        {
            EXPECT_EQ((a * b).abs(), a.abs() * b.abs())
                << "|(" << a.toString() << " * " << b.toString() << ")|";
            ++pairs;
        }
    }
    EXPECT_EQ(pairs, 784u);
}

// =====================================================================
// Randomized conformance (the whole library: Mul.lean, Add.lean, Div.lean, Abs.lean,
// Algebra.lean, Monotone.lean, Distrib.lean, Assoc.lean, Reciprocal.lean,
// AbsoluteValue.lean, PowAttainment.lean).
// The checks of the grid are repeated on random interval numbers whose endpoints are chosen
// so that every sum, difference and product of this section is exact in `double`:
// ±m·2^e with 1 ≤ m ≤ 15 and |e| ≤ 6, together with 0 and ±inf (for divisors: ±2^e, whose
// reciprocals are exact too). On such interval numbers the laws that Lean proves for the
// arithmetic of the extended reals must hold exactly in the implementation, not only up to
// rounding. Every law asserted below is proved in Lean, and the comments say where. A fixed
// seed makes every run the same. The tests are finite conformance checks with a reproducible
// seed, not proofs.
// =====================================================================

namespace
{

// The endpoints of the section, ordered as generated; see the comment above.
const std::vector<double>& exactValues()
{
    static const std::vector<double> values = [] {
        std::vector<double> v{0.0, INF, -INF};
        for (int e = -6; e <= 6; ++e)
        {
            for (int m = 1; m <= 15; ++m)
            {
                v.push_back(std::ldexp(static_cast<double>(m), e));
                v.push_back(-std::ldexp(static_cast<double>(m), e));
            }
        }
        return v;
    }();
    return values;
}

// The endpoints of divisors: 0, ±inf and the powers of two whose reciprocals are exact.
const std::vector<double>& exactDivisorValues()
{
    static const std::vector<double> values = [] {
        std::vector<double> v{0.0, INF, -INF};
        for (int e = -6; e <= 6; ++e)
        {
            v.push_back(std::ldexp(1.0, e));
            v.push_back(-std::ldexp(1.0, e));
        }
        return v;
    }();
    return values;
}

// A random interval number with endpoints in `values`.
IntervalNumber pickInterval(std::mt19937_64& rng, const std::vector<double>& values)
{
    std::uniform_int_distribution<std::size_t> pick(0u, values.size() - 1u);
    const double a = values[pick(rng)];
    const double b = values[pick(rng)];
    return IntervalNumber(std::min(a, b), std::max(a, b));
}

// A value of `exactValues()` that lies in `interval`; its lower endpoint if none is drawn.
double pickPoint(std::mt19937_64& rng, const IntervalNumber& interval)
{
    std::uniform_int_distribution<std::size_t> pick(0u, exactValues().size() - 1u);
    for (int tries = 0; tries < 200; ++tries)
    {
        const double x = exactValues()[pick(rng)];
        if (liesIn(interval, x))
        {
            return x;
        }
    }
    return interval.getX0();
}

// The four numbers as two nested interval numbers: `[a, d]` contains `[b, c]`.
std::pair<IntervalNumber, IntervalNumber> nestedIntervals(std::mt19937_64& rng)
{
    std::uniform_int_distribution<std::size_t> pick(0u, exactValues().size() - 1u);
    std::vector<double> v{exactValues()[pick(rng)], exactValues()[pick(rng)],
                          exactValues()[pick(rng)], exactValues()[pick(rng)]};
    std::sort(v.begin(), v.end());
    return {IntervalNumber(v[0u], v[3u]), IntervalNumber(v[1u], v[2u])};
}

bool containsZero(const IntervalNumber& interval)
{
    return interval.getX0() <= 0.0 && 0.0 <= interval.getX1();
}

// True when `base ^ exponent` lies in the admissible domain of Def. 4.7: the base is strictly
// positive, or the base and the exponent are non-negative, or the exponent is a single
// non-negative integer, or a single negative integer and the base does not contain 0.
bool admissiblePower(const IntervalNumber& base, const IntervalNumber& exponent)
{
    const bool pointInteger = exponent.getX0() == exponent.getX1() && std::isfinite(exponent.getX0()) &&
                              std::floor(exponent.getX0()) == exponent.getX0();
    return base.getX0() > 0.0 || (base.getX0() >= 0.0 && exponent.getX0() >= 0.0) ||
           (pointInteger && exponent.getX0() >= 0.0) ||
           (pointInteger && exponent.getX0() < 0.0 && !containsZero(base));
}

// The hull of the values of the value map at the critical pairs (Prop. 4.8): `false` when a
// critical pair has no value.
bool cornerFormulaValue(const IntervalNumber& base, const IntervalNumber& exponent, IntervalNumber& value)
{
    std::vector<double> xs{base.getX0(), base.getX1()};
    std::vector<double> ys{exponent.getX0(), exponent.getX1()};
    if (containsZero(base))
    {
        xs.push_back(0.0);
    }
    if (containsZero(exponent))
    {
        ys.push_back(0.0);
    }
    bool first = true;
    for (double x : xs)
    {
        for (double y : ys)
        {
            const IntervalNumber v = pointPowerValue(x, y);
            if (v.isNaN())
            {
                return false;
            }
            value = first ? v : value.join(v);
            first = false;
        }
    }
    return !first;
}

} // namespace

TEST(IntervalNumber, Conformance_RandomSoundness)
{
    // For every operation, the result for points of the operands lies in the result for the
    // operands; for division the divisor must be nonzero, as a real quotient by 0 is undefined
    // (Theorem 6.2). The interval operations are total, and so is the interval quotient.
    std::mt19937_64 rng(1u);
    std::size_t runs = 0u;
    std::size_t zeroDivisors = 0u;
    for (std::size_t run = 0u; run < 20000u; ++run)
    {
        const IntervalNumber i = pickInterval(rng, exactValues());
        const IntervalNumber j = pickInterval(rng, exactValues());
        const IntervalNumber x(pickPoint(rng, i));
        const IntervalNumber y(pickPoint(rng, j));
        EXPECT_TRUE(isSubset(x + y, i + j)) << run << ": " << x.toString() << " + " << y.toString();
        EXPECT_TRUE(isSubset(x - y, i - j)) << run << ": " << x.toString() << " - " << y.toString();
        EXPECT_TRUE(isSubset(x * y, i * j)) << run << ": " << x.toString() << " * " << y.toString();
        EXPECT_TRUE(isSubset(x.abs(), i.abs())) << run << ": " << x.toString();
        EXPECT_TRUE(isSubset(-x, -i)) << run << ": " << x.toString();
        EXPECT_FALSE((i / j).isNaN()) << run;
        if (y != IntervalNumber(0.0))
        {
            EXPECT_TRUE(isSubset(x / y, i / j)) << run << ": " << x.toString() << " / " << y.toString();
        }
        else
        {
            ++zeroDivisors;
        }
        ++runs;
    }
    EXPECT_EQ(runs, 20000u);
    // The divisor point y is drawn from the values of the section that lie in J, so it is 0
    // with a probability of about 0.0035 (0 must lie in J and be the value drawn): about 70 of
    // the 20000 runs, for which the soundness of the division is skipped. The exact number
    // depends on the seed and on the standard library.
    EXPECT_GT(zeroDivisors, 20u);
}

TEST(IntervalNumber, Conformance_RandomLaws)
{
    // The laws of the paper on random interval numbers: commutativity and associativity of +,
    // commutativity of *, the identities, the laws of negation and of the absolute value
    // (`neg_neg`, `abs_neg`, `abs_mul`), the join-semilattice laws, sub-distributivity,
    // associativity of * away from 0 and on bounded interval numbers
    // (`mul_assoc_of_notMem_zero`, `mul_assoc_of_bounded`), negation and multiplication
    // (`neg_mul_eq`), and inclusion monotonicity.
    std::mt19937_64 rng(2u);
    std::size_t triples = 0u;
    std::size_t intersecting = 0u;
    std::size_t associativeProducts = 0u;
    std::size_t boundedProducts = 0u;
    std::size_t negatedProducts = 0u;
    std::size_t monotoneDivisions = 0u;
    const auto isBounded = [](const IntervalNumber& interval) {
        return std::isfinite(interval.getX0()) && std::isfinite(interval.getX1());
    };
    for (std::size_t run = 0u; run < 20000u; ++run)
    {
        const IntervalNumber i = pickInterval(rng, exactValues());
        const IntervalNumber j = pickInterval(rng, exactValues());
        const IntervalNumber k = pickInterval(rng, exactValues());
        EXPECT_TRUE(sameInterval(i + j, j + i)) << run;
        EXPECT_TRUE(sameInterval(i * j, j * i)) << run;
        EXPECT_TRUE(sameInterval((i + j) + k, i + (j + k))) << run;
        EXPECT_TRUE(sameInterval(i + IntervalNumber(0.0), i)) << run;
        EXPECT_TRUE(sameInterval(i * IntervalNumber(1.0), i)) << run;
        EXPECT_TRUE(sameInterval(-(-i), i)) << run;
        EXPECT_TRUE(sameInterval(-(i + j), (-j) + (-i))) << run;
        EXPECT_TRUE(sameInterval(i - j, i + (-j))) << run;
        EXPECT_TRUE(sameInterval(-i, -1.0 * i)) << run;
        EXPECT_TRUE(sameInterval(i.abs(), (-i).abs())) << run;
        // Lean: `abs_mul`.
        EXPECT_TRUE(sameInterval((i * j).abs(), i.abs() * j.abs())) << run;
        EXPECT_TRUE(sameInterval(i.join(j), j.join(i))) << run;
        EXPECT_TRUE(sameInterval(i.join(j).join(k), i.join(j.join(k)))) << run;
        EXPECT_TRUE(sameInterval(i.join(i), i)) << run;
        if (i.getX0() <= j.getX1() && j.getX0() <= i.getX1())
        {
            // the meet exists: it is commutative, idempotent and absorbed by the join
            EXPECT_TRUE(sameInterval(i.meet(j), j.meet(i))) << run;
            EXPECT_TRUE(sameInterval(i.meet(i), i)) << run;
            EXPECT_TRUE(sameInterval(i.meet(i.join(j)), i)) << run;
            ++intersecting;
        }
        // sub-distributivity, exactly
        EXPECT_TRUE(isSubset(i * (j + k), i * j + i * k)) << run;
        if (!containsZero(i) && !containsZero(j) && !containsZero(k))
        {
            EXPECT_TRUE(sameInterval((i * j) * k, i * (j * k))) << run;
            ++associativeProducts;
        }
        // associativity on bounded interval numbers, whether or not they contain 0: the triple
        // products of the endpoints are exact, so the equality is exact
        if (isBounded(i) && isBounded(j) && isBounded(k))
        {
            EXPECT_TRUE(sameInterval((i * j) * k, i * (j * k))) << run;
            ++boundedProducts;
        }
        // negation and multiplication: when no endpoint of i is 0, or no endpoint of j is
        // infinite (the exception is pinned by
        // Formalization_NegationDoesNotCommuteWithMultiplication)
        if ((i.getX0() != 0.0 && i.getX1() != 0.0) ||
            (std::isfinite(j.getX0()) && std::isfinite(j.getX1())))
        {
            EXPECT_TRUE(sameInterval((-i) * j, -(i * j))) << run << ": (-" << i.toString() << ") * "
                                                         << j.toString();
            ++negatedProducts;
        }
        // inclusion monotonicity, with the single obstruction: division by the point 0
        const auto [a, aInner] = nestedIntervals(rng);
        const auto [b, bInner] = nestedIntervals(rng);
        EXPECT_TRUE(isSubset(aInner + bInner, a + b)) << run;
        EXPECT_TRUE(isSubset(aInner - bInner, a - b)) << run;
        EXPECT_TRUE(isSubset(aInner * bInner, a * b)) << run;
        EXPECT_TRUE(isSubset(aInner.abs(), a.abs())) << run;
        if (b != IntervalNumber(0.0))
        {
            EXPECT_TRUE(isSubset(aInner / bInner, a / b)) << run;
            ++monotoneDivisions;
        }
        ++triples;
    }
    EXPECT_EQ(triples, 20000u);
    EXPECT_GT(intersecting, 5000u);
    // an interval avoids 0 with probability about 0.5, a triple with about 0.12
    EXPECT_GT(associativeProducts, 2000u);
    // an interval is bounded with probability (391 / 393)^2, a triple with about 0.97
    EXPECT_GT(boundedProducts, 19000u);
    EXPECT_GT(negatedProducts, 5000u);
    EXPECT_GT(monotoneDivisions, 19900u);
}

TEST(IntervalNumber, Conformance_RandomDivision)
{
    // Division is `I · (1 / J)` (`div_eq_of_ne`), with the signed zero of Def. 4.5 for the
    // divisor [-inf, -inf] (`div_neg_top`). A divisor that contains no 0 and is not a point
    // interval at +inf or -inf is inverted by taking its reciprocal again (`recip_recip`), and
    // `I` is contained in `(I / J) · J` for such a divisor (`le_div_mul`). The two infinite
    // points are excluded because their reciprocal is [0, 0], whose reciprocal is the full
    // range by the convention of Def. 4.4 (Limitation 3 of the paper).
    std::mt19937_64 rng(3u);
    std::size_t runs = 0u;
    std::size_t inverted = 0u;
    std::size_t signedZero = 0u;
    const IntervalNumber minusInfinity(-INF);
    const IntervalNumber plusInfinity(INF);
    const IntervalNumber one(1.0);
    for (std::size_t run = 0u; run < 20000u; ++run)
    {
        const IntervalNumber i = pickInterval(rng, exactValues());
        const IntervalNumber j = pickInterval(rng, exactDivisorValues());
        if (j == minusInfinity)
        {
            EXPECT_TRUE(sameInterval(i / j, (-i) * IntervalNumber(0.0))) << run;
            ++signedZero;
        }
        else
        {
            EXPECT_TRUE(sameInterval(i / j, i * (one / j))) << run;
        }
        const IntervalNumber x(pickPoint(rng, i));
        const IntervalNumber y(pickPoint(rng, j));
        if (y != IntervalNumber(0.0))
        {
            EXPECT_TRUE(isSubset(x / y, i / j)) << run;
        }
        if (!containsZero(j) && j != minusInfinity && j != plusInfinity)
        {
            EXPECT_TRUE(sameInterval(one / (one / j), j)) << run;
            EXPECT_TRUE(isSubset(i, (i / j) * j)) << run;
            ++inverted;
        }
        ++runs;
    }
    EXPECT_EQ(runs, 20000u);
    // Divisors avoiding 0 and the two infinite points: both endpoints signed powers of two of one
    // sign, or one of them with inf of the same sign: 390 of the 29^2 = 841 pairs, so about 9300.
    EXPECT_GT(inverted, 8000u);
    // 1 of the 841 pairs of divisor values is the point -inf: about 24.
    EXPECT_GT(signedZero, 5u);
}

TEST(IntervalNumber, Conformance_RandomPowersAgreeWithTheCornerFormula)
{
    // Random powers on the admissible domain: the value is the hull of the values of the value
    // map at the critical pairs (Prop. 4.8); outside the domain it is NaN.
    std::mt19937_64 rng(4u);
    std::vector<double> integers;
    for (int n = -6; n <= 6; ++n)
    {
        integers.push_back(static_cast<double>(n));
    }
    std::size_t runs = 0u;
    std::size_t compared = 0u;
    std::size_t undefined = 0u;
    for (std::size_t run = 0u; run < 20000u; ++run)
    {
        const IntervalNumber base = pickInterval(rng, exactValues());
        const std::size_t kind = rng() % 3u;
        double e0 = 0.0;
        double e1 = 0.0;
        if (kind == 0u)
        {
            // a point integer
            e0 = integers[rng() % integers.size()];
            e1 = e0;
        }
        else if (kind == 1u)
        {
            // an interval between two integers
            e0 = integers[rng() % integers.size()];
            e1 = integers[rng() % integers.size()];
            if (e0 > e1)
            {
                std::swap(e0, e1);
            }
        }
        else
        {
            // a half-line of exponents
            if (rng() % 2u == 0u)
            {
                e0 = integers[rng() % integers.size()];
                e1 = INF;
            }
            else
            {
                e0 = -INF;
                e1 = integers[rng() % integers.size()];
            }
        }
        const IntervalNumber exponent(e0, e1);
        const bool admissible = admissiblePower(base, exponent);
        const IntervalNumber value = base.pow(exponent);
        EXPECT_EQ(!value.isNaN(), admissible) << run << ": " << base.toString() << " ^ " << exponent.toString();
        if (!admissible)
        {
            ++undefined;
            continue;
        }
        IntervalNumber expected;
        ASSERT_TRUE(cornerFormulaValue(base, exponent, expected)) << run;
        EXPECT_TRUE(sameInterval(value, expected))
            << run << ": " << base.toString() << " ^ " << exponent.toString() << ": "
            << value.toString() << " versus " << expected.toString();
        ++compared;
        ++runs;
    }
    EXPECT_EQ(compared + undefined, 20000u);
    // About 44 % of the pairs are admissible (a positive base, or a non-negative base with a
    // non-negative exponent, or a point integer exponent with a base avoiding 0), so about 8700.
    EXPECT_GT(compared, 8000u);
    EXPECT_GT(undefined, 5000u);
}

TEST(IntervalNumber, Conformance_RandomSignsDecideAssociativity)
{
    // Proposition 5.13 on random triples in which infinite and zero endpoints are frequent: each
    // endpoint is -inf, 0 or +inf with probability 1/5 each, and a value of `exactValues()`
    // otherwise. The sign is a homomorphism for the product (`sgnI_mul`), and a triple is
    // associative exactly when the triple of its signs is (`mul_assoc_iff_sgnI`). The products of
    // three finite endpoints are exact, so the comparisons are exact.
    std::mt19937_64 rng(5u);
    const auto pickEndpoint = [&rng]() -> double {
        const std::size_t kind = rng() % 5u;
        if (kind == 0u)
        {
            return -INF;
        }
        if (kind == 1u)
        {
            return 0.0;
        }
        if (kind == 2u)
        {
            return INF;
        }
        return exactValues()[rng() % exactValues().size()];
    };
    const auto pick = [&pickEndpoint]() {
        const double a = pickEndpoint();
        const double b = pickEndpoint();
        return IntervalNumber(std::min(a, b), std::max(a, b));
    };
    std::size_t runs = 0u;
    std::size_t notAssociative = 0u;
    for (std::size_t run = 0u; run < 20000u; ++run)
    {
        const IntervalNumber i = pick();
        const IntervalNumber j = pick();
        const IntervalNumber k = pick();
        const IntervalNumber si = signOf(i);
        const IntervalNumber sj = signOf(j);
        const IntervalNumber sk = signOf(k);
        EXPECT_TRUE(sameInterval(signOf(i * j), si * sj))
            << run << ": " << i.toString() << " * " << j.toString();
        const bool associative = sameInterval((i * j) * k, i * (j * k));
        EXPECT_EQ(associative, sameInterval((si * sj) * sk, si * (sj * sk)))
            << run << ": (" << i.toString() << " * " << j.toString() << ") * " << k.toString();
        notAssociative += associative ? 0u : 1u;
        ++runs;
    }
    EXPECT_EQ(runs, 20000u);
    // About 7 % of the triples of this distribution are not associative (1466 with this seed),
    // so both outcomes of the comparison are exercised.
    EXPECT_GT(notAssociative, 1000u);
    EXPECT_LT(notAssociative, 19000u);
}

// ---------------------------------------------------------------------
// The header in two translation units. SecondTranslationUnit.cpp includes IntervalNumber.hpp as
// well, and the program links because the functions that the header defines outside the class
// are inline. The function declared here is defined in that file and uses all nine of them.
// ---------------------------------------------------------------------

IntervalNumber evaluatedInSecondTranslationUnit(const IntervalNumber& a, const IntervalNumber& b);

TEST(IntervalNumber, HeaderOnly_IsUsableFromTwoTranslationUnits)
{
    const IntervalNumber a{1.0, 2.0};
    const IntervalNumber b{2.0, 4.0};
    const IntervalNumber here =
        join(abs(2.0 * a + 1.0 / b), meet(pow(a, 2.0), pow(a, IntervalNumber(2.0)))) - (1.0 - b) + (1.0 + a);

    EXPECT_EQ(evaluatedInSecondTranslationUnit(a, b), here);
    // 2a = [2, 4] and 1/b = [1/4, 1/2] add up to [9/4, 9/2]; a^2 = [1, 4]; the join is [1, 9/2];
    // subtracting 1 - b = [-3, -1] gives [2, 15/2], and adding 1 + a = [2, 3] gives [4, 21/2].
    EXPECT_EQ(here, IntervalNumber(4.0, 10.5));
}

int main(int argc, char** argv)
{
    testing::InitGoogleTest(&argc, argv);

    return RUN_ALL_TESTS();
}
