#ifndef INTERVALNUMBER_HPP_
#define INTERVALNUMBER_HPP_

#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <set>
#include <string>
#include <vector>

// Constants for convenience.
static constexpr double INF = std::numeric_limits<double>::infinity();
static constexpr double QUIET_NAN = std::numeric_limits<double>::quiet_NaN();

/**
 * Represents an interval number [x0, x1]in using extended real numbers.
 * 
 * This class implements interval arithmetic for handling indeterminate forms
 * such as 0*∞, 0/0, ∞-∞, etc. according to the mathematical definitions
 * in the ZeroInfinity paper.
 */
class IntervalNumber {

private:

    // Internal storage for interval endpoints [x0, x1]
    std::array<double, 2u> m_interval{0.0, 0.0};

    /**
     * Validates and normalizes the interval to ensure x0 <= x1.
     * If either bound is NaN, the entire interval becomes NaN.
     * A negative zero is normalized to zero: the extended reals carry no
     * signed zero (the sign of a zero obtained from Rule II is kept on the
     * interval, not on the endpoint).
     */
    void check() noexcept
    {
        if (m_interval[0u] > m_interval[1u])
        {
            auto x = m_interval[0u];
            m_interval[0u] = m_interval[1u];
            m_interval[1u] = x;
        }

        if (std::isnan(m_interval[0u]) || std::isnan(m_interval[1u]))
        {
            m_interval[0u] = std::numeric_limits<double>::quiet_NaN();
            m_interval[1u] = std::numeric_limits<double>::quiet_NaN();
        }
        else
        {
            if (m_interval[0u] == 0.0)
            {
                m_interval[0u] = 0.0;
            }

            if (m_interval[1u] == 0.0)
            {
                m_interval[1u] = 0.0;
            }
        }
    }

public:

    /**
     * Default constructor.
     * Initializes interval to [0, 0]in.
     */
    IntervalNumber() noexcept
    {
        check();
    }

    /**
     * Single value constructor.
     * Creates a point interval [x0, x0]in.
     * 
     * @param x0 The single value for both endpoints
     */
    IntervalNumber(double x0) noexcept :
        m_interval{x0, x0}
    {
        check();
    }

    /**
     * Interval constructor.
     * Creates an interval [x0, x1]in. Automatically ensures x0 <= x1.
     * 
     * @param x0 Lower bound
     * @param x1 Upper bound
     */
    IntervalNumber(double x0, double x1) noexcept :
        m_interval{x0, x1}
    {
        check();
    }

    /**
     * Gets the lower bound of the interval.
     * 
     * @return The value x0
     */
    double getX0() const noexcept
    {
        return m_interval[0u];
    }

    /**
     * Gets the upper bound of the interval.
     * 
     * @return The value x1
     */
    double getX1() const noexcept
    {
        return m_interval[1u];
    }

    /**
     * Converts the interval to a string representation.
     * 
     * @return String in format "[x0, x1]in"
     */
    std::string toString() const noexcept
    {
        return "[" + std::to_string(m_interval[0u]) + ", " + std::to_string(m_interval[1u]) + "]in";
    }

    /**
     * Equality operator.
     * Two intervals are equal if both endpoints match exactly.
     * 
     * @param other The interval to compare with
     * @return true if intervals are equal, false otherwise
     */
    bool operator==(const IntervalNumber& other) const noexcept
    {
        return (getX0() == other.getX0()) && (getX1() == other.getX1());
    }

    /**
     * Inequality operator.
     * 
     * @param other The interval to compare with
     * @return true if intervals are not equal, false otherwise
     */
    bool operator!=(const IntervalNumber& other) const noexcept
    {
        return (getX0() != other.getX0()) || (getX1() != other.getX1());
    }

    /**
     * Interval multiplication: [x0,x1]in * [y0,y1]in
     * 
     * Computes [min(x0*y0, x0*y1, x1*y0, x1*y1), max(x0*y0, x0*y1, x1*y0, x1*y1)]in
     * Handles indeterminate forms:
     *   - 0 * ∞ = [0, ∞]in (Rule I)
     *   - 0 * -∞ = [-∞, 0]in (Rule II)
     */
    IntervalNumber operator*(const IntervalNumber& other) const noexcept
    {
        std::set<double> results{};

        for (std::size_t l = 0u; l < 2u; l++)
        {
            for (std::size_t r = 0u; r < 2u; r++)
            {
                auto result = m_interval[l] * other.m_interval[r];
                if (!std::isnan(result))
                {
                    results.insert(result);
                }
                else
                {
                    if ((m_interval[l] == -INF && other.m_interval[r] == 0.0) || (m_interval[l] == 0.0 && other.m_interval[r] == -INF))
                    {
                        results.insert(-INF);
                        results.insert(0.0);
                    }
                    if ((m_interval[l] == 0.0 && other.m_interval[r] == INF) || (m_interval[l] == INF && other.m_interval[r] == 0.0))
                    {
                        results.insert(0.0);
                        results.insert(INF);
                    }
                }
            }
        }

        if (results.empty())
        {
            return IntervalNumber(QUIET_NAN);
        }

        return IntervalNumber(*results.begin(), *results.rbegin());
    }

    /**
     * Scalar multiplication operator.
     * Multiplies interval by a scalar value.
     * 
     * @param x Scalar value
     * @return Resulting interval
     */
    IntervalNumber operator*(double x) const noexcept
    {
        return *this * IntervalNumber(x);
    }

    /**
     * Interval addition: [x0,x1]in + [y0,y1]in = [x0+y0, x1+y1]in
     * 
     * Handles indeterminate form:
     *   - ∞ + (-∞) = [-∞, ∞]in
     * 
     * @param other The interval to add
     * @return Resulting interval
     */
    IntervalNumber operator+(const IntervalNumber& other) const noexcept
    {
        std::set<double> results{};

        for (std::size_t i = 0u; i < 2u; i++)
        {
            auto result = m_interval[i] + other.m_interval[i];
            if (!std::isnan(result))
            {
                results.insert(result);
            }
            else
            {
                if ((m_interval[i] == -INF && other.m_interval[i] == INF) || (m_interval[i] == INF && other.m_interval[i] == -INF))
                {
                    results.insert(-INF);
                    results.insert(INF);
                }
            }
        }

        if (results.empty())
        {
            return IntervalNumber(QUIET_NAN);
        }

        return IntervalNumber(*results.begin(), *results.rbegin());
    }

    /**
     * Scalar addition operator.
     * Adds a scalar value to the interval.
     * 
     * @param x Scalar value
     * @return Resulting interval
     */
    IntervalNumber operator+(double x) const noexcept
    {
        return *this + IntervalNumber(x);
    }

    /**
     * Interval subtraction: [x0,x1]in - [y0,y1]in = [x0-y1, x1-y0]in
     * 
     * Handles indeterminate forms:
     *   - ∞ - ∞ = [-∞, ∞]in
     *   - (-∞) - (-∞) = [-∞, ∞]in
     * 
     * @param other The interval to subtract
     * @return Resulting interval
     */
    IntervalNumber operator-(const IntervalNumber& other) const noexcept
    {
        std::set<double> results{};

        for (std::size_t i = 0u; i < 2u; i++)
        {
            auto k = (i + 1u) % 2u;

            auto result = m_interval[i] - other.m_interval[k];
            if (!std::isnan(result))
            {
                results.insert(result);
            }
            else
            {
                if ((m_interval[i] == INF && other.m_interval[k] == INF) || (m_interval[i] == -INF && other.m_interval[k] == -INF))
                {
                    results.insert(-INF);
                    results.insert(INF);
                }
            }
        }

        if (results.empty())
        {
            return IntervalNumber(QUIET_NAN);
        }

        return IntervalNumber(*results.begin(), *results.rbegin());
    }

    /**
     * Scalar subtraction operator.
     * Subtracts a scalar value from the interval.
     * 
     * @param x Scalar value
     * @return Resulting interval
     */
    IntervalNumber operator-(double x) const noexcept
    {
        return *this - IntervalNumber(x);
    }

    /**
     * Interval division: [x0,x1]in / [y0,y1]in := [x0,x1]in * (1/[y0,y1]in)
     *
     * Reciprocal of [y0, y1] is computed by case analysis (see paper §4.4):
     *   - [0, 0]                   -> [-∞, ∞]   (paper convention; division total)
     *   - y0 > 0, y1 > 0           -> [1/y1, 1/y0]
     *   - y1 < 0, y0 < 0           -> [1/y1, 1/y0]
     *   - y0 == 0, y1 > 0          -> [1/y1, +∞]   (1/0+ = +∞)
     *   - y0 < 0, y1 == 0          -> [-∞, 1/y0]   (1/0- = -∞)
     *   - y0 < 0 < y1 (zero-spanning) -> [-∞, +∞] (loss of tightness; hull of two unbounded branches)
     *
     * Point divisor [-∞, -∞]: the **signed zero** 0⁻ of Rule II (paper Def. 4.5).
     * The reciprocal of -∞ is a zero approached from below. The interval
     * [0, 0] carries no sign, so the sign is kept on the dividend:
     *   - I / [-∞, -∞] := (-I) * [0, 0]
     * With the unsigned reciprocal this would be I * [0, 0], which yields
     * (+∞)/(-∞) = [0, +∞] although n/(-n) -> -1, and (-∞)/(-∞) = [-∞, 0]
     * although (-n)/(-n) -> 1.
     *
     * Indeterminate forms emerging from this scheme:
     *   - 0/0 = [0,0] * [-∞, ∞] = [-∞, ∞]
     *   - ∞/∞ = [∞,∞] * [0,0] = [0, ∞]       (via 0·∞ rule in operator*)
     *   - ∞/(-∞) = (-∞) * [0,0] = [-∞, 0]    (via 0·(-∞) rule in operator*)
     *   - (-∞)/(-∞) = (∞) * [0,0] = [0, ∞]
     *
     * @param other The interval to divide by
     * @return Resulting interval
     */
    IntervalNumber operator/(const IntervalNumber& other) const noexcept
    {
        // NaN propagation
        if (std::isnan(m_interval[0u]) || std::isnan(other.m_interval[0u]))
        {
            return IntervalNumber(QUIET_NAN);
        }

        const double y0 = other.m_interval[0u];
        const double y1 = other.m_interval[1u];

        // Divisor is the point [-∞, -∞]: the signed zero 0⁻ of Rule II
        // (paper Def. 4.5), I / [-∞, -∞] := (-I) * [0, 0].
        if (y0 == -INF && y1 == -INF)
        {
            return (-*this) * IntervalNumber(0.0);
        }

        // Divisor is the point [0, 0]: by convention, division returns the full hull.
        if (y0 == 0.0 && y1 == 0.0)
        {
            return IntervalNumber(-INF, INF);
        }

        double r_lo;
        double r_hi;

        if (y0 > 0.0)
        {
            // Strictly positive divisor.
            r_lo = 1.0 / y1;
            r_hi = 1.0 / y0;
        }
        else if (y1 < 0.0)
        {
            // Strictly negative divisor.
            r_lo = 1.0 / y1;
            r_hi = 1.0 / y0;
        }
        else if (y0 == 0.0)
        {
            // [0, y1] with y1 > 0; lower bound of reciprocal is 1/y1, upper is +∞.
            r_lo = 1.0 / y1;
            r_hi = INF;
        }
        else if (y1 == 0.0)
        {
            // [y0, 0] with y0 < 0; lower bound is -∞, upper is 1/y0 (negative, or 0 for y0 = -∞).
            r_lo = -INF;
            r_hi = 1.0 / y0;
        }
        else
        {
            // y0 < 0 < y1: divisor strictly contains zero. The exact reciprocal
            // is (-∞, 1/y0] ∪ [1/y1, +∞); to preserve closure within \mathcal{I}
            // we take the convex hull, which is [-∞, +∞]. This is sound but
            // not tight (paper §4.4, Limitation 2).
            r_lo = -INF;
            r_hi = INF;
        }

        return *this * IntervalNumber(r_lo, r_hi);
    }

    /**
     * Scalar division operator.
     * Divides the interval by a scalar value.
     * 
     * @param x Scalar value
     * @return Resulting interval
     */
    IntervalNumber operator/(double x) const noexcept
    {
        return *this / IntervalNumber(x);
    }

    /**
     * Absolute value of interval (defined by order, not by endpoint product):
     *   |[x0, x1]|in = [x0, x1]                       if 0 <= x0
     *   |[x0, x1]|in = [-x1, -x0]                     if x1 <= 0
     *   |[x0, x1]|in = [0, max(-x0, x1)]              if x0 < 0 < x1
     *
     * Using order rather than the product x0·x1 avoids the indeterminate form
     * 0·∞ that would arise for intervals such as [0, ∞] or [-∞, 0]
     * (paper §4.6).
     *
     * @return Absolute value as interval
     */
    IntervalNumber abs() const noexcept
    {
        const double a0 = m_interval[0u];
        const double a1 = m_interval[1u];

        if (std::isnan(a0) || std::isnan(a1))
        {
            return IntervalNumber(QUIET_NAN);
        }

        if (a0 >= 0.0)
        {
            return IntervalNumber(a0, a1);
        }
        if (a1 <= 0.0)
        {
            return IntervalNumber(-a1, -a0);
        }
        return IntervalNumber(0.0, std::max(-a0, a1));
    }

    /**
     * Negation: -[x0, x1]in = [-x1, -x0]in, that is, (-1) * [x0, x1]in.
     * Negation is an involution: -(-I) = I.
     */
    IntervalNumber operator-() const noexcept
    {
        if (std::isnan(m_interval[0u]))
        {
            return IntervalNumber(QUIET_NAN);
        }

        return IntervalNumber(-m_interval[1u], -m_interval[0u]);
    }

    /**
     * Join: the smallest interval number containing both operands,
     * [min(x0, y0), max(x1, y1)]in. Join is commutative, associative and
     * idempotent; I[-inf, +inf]in is absorbing. NaN propagates.
     */
    IntervalNumber join(const IntervalNumber& other) const noexcept
    {
        if (std::isnan(m_interval[0u]) || std::isnan(other.m_interval[0u]))
        {
            return IntervalNumber(QUIET_NAN);
        }

        return IntervalNumber(std::min(getX0(), other.getX0()), std::max(getX1(), other.getX1()));
    }

    /**
     * Meet: the intersection [max(x0, y0), min(x1, y1)]in of two interval numbers.
     * Meet is commutative, associative and idempotent where defined; it returns NaN
     * when the two intervals are disjoint. NaN propagates.
     */
    IntervalNumber meet(const IntervalNumber& other) const noexcept
    {
        if (std::isnan(m_interval[0u]) || std::isnan(other.m_interval[0u]))
        {
            return IntervalNumber(QUIET_NAN);
        }

        const double lo = std::max(getX0(), other.getX0());
        const double hi = std::min(getX1(), other.getX1());

        if (lo > hi)
        {
            return IntervalNumber(QUIET_NAN);
        }

        return IntervalNumber(lo, hi);
    }

    /**
     * True if this interval number is NaN (undefined).
     */
    bool isNaN() const noexcept
    {
        return std::isnan(m_interval[0u]);
    }

    /**
     * Power operation: [x0,x1]in ^ [y0,y1]in (paper Def. 4.7)
     *
     * On the admissible domain the result is the hull of the image set, the
     * values of the value map V^ at all points of [x0,x1] x [y0,y1]. By the
     * corner formula (paper Proposition 4.8) this hull is determined by the
     * values at the critical pairs: the pairs of a critical base (x0, x1, and
     * 0 if it lies in [x0,x1]) with a critical exponent (y0, y1, and 0 if it
     * lies in [y0,y1]). Outside the admissible domain the power is undefined
     * and the result is NaN.
     *
     * The value map V^ returns {0, +inf} at the indeterminate-form points
     * (0,0), (1, +/- inf) and (+inf, 0): whenever such a point lies in
     * [x0,x1] x [y0,y1] the hull contains 0 and +inf. The point (-inf, 0) is
     * not indeterminate: (-inf)^0 = 1, as for every finite, nonzero base
     * (paper §4.7, Theorem 6.1).
     *
     * Scalar exponents are automatically converted to single-point intervals.
     */
    IntervalNumber pow(const IntervalNumber& exponent) const noexcept
    {
        const double bLo = m_interval[0u];
        const double bHi = m_interval[1u];
        const double eLo = exponent.m_interval[0u];
        const double eHi = exponent.m_interval[1u];

        // NaN propagation.
        if (std::isnan(bLo) || std::isnan(bHi) || std::isnan(eLo) || std::isnan(eHi))
        {
            return IntervalNumber(QUIET_NAN);
        }

        // Admissible domain (paper Def. 4.7). Exponentiation is partial; for
        // any pair (I, E) outside the admissible domain the operation is
        // mathematically undefined and is reported as NaN. The admissible
        // cases are:
        //   (i)   base strictly positive            (bLo > 0)
        //   (ii)  base and exponent non-negative     (bLo >= 0 and eLo >= 0)
        //   (iii) exponent a single non-neg integer  (E = {n}, n >= 0)
        //   (iv)  exponent a single neg integer and  (E = {n}, n < 0, 0 not in I)
        const bool baseContainsZero = (bLo <= 0.0 && bHi >= 0.0);
        const bool exponentIsPointInteger =
            (eLo == eHi) && std::isfinite(eLo) && (std::floor(eLo) == eLo);

        bool admissible = false;
        if (bLo > 0.0)
        {
            admissible = true;                                          // (i)
        }
        else if (bLo >= 0.0 && eLo >= 0.0)
        {
            admissible = true;                                          // (ii)
        }
        else if (exponentIsPointInteger && eLo >= 0.0)
        {
            admissible = true;                                          // (iii)
        }
        else if (exponentIsPointInteger && eLo < 0.0 && !baseContainsZero)
        {
            admissible = true;                                          // (iv)
        }

        if (!admissible)
        {
            return IntervalNumber(QUIET_NAN);
        }

        std::set<double> results{};

        // Value map V^ at the indeterminate-form points that lie in I x E:
        // (0,0), (1, +/-inf) and (+inf, 0). Whenever such a point lies in
        // I x E the hull contains both 0 and +inf. The point (-inf, 0) is
        // not indeterminate: std::pow(-inf, 0) is 1.
        const bool baseContainsOne = (bLo <= 1.0 && bHi >= 1.0);
        const bool baseContainsPosInf = (bHi == INF);
        const bool expContainsZero = (eLo <= 0.0 && eHi >= 0.0);
        const bool expContainsInf  = (eHi == INF) || (eLo == -INF);

        if ((baseContainsZero && expContainsZero) ||   // (0, 0)
            (baseContainsOne  && expContainsInf)  ||   // (1, +/-inf)
            (baseContainsPosInf && expContainsZero))   // (+inf, 0)
        {
            results.insert(0.0);
            results.insert(INF);
        }

        // The values at the four corners. By the corner formula (paper
        // Prop. 4.8) the hull is determined by the values at the critical
        // pairs, and the critical pairs that are not corners need no
        // evaluation of their own: an indeterminate-form point contributes
        // {0, +inf} (inserted above); the base 0 inside I occurs only with a
        // point integer exponent n, where 0^n = 0 lies between the corner
        // values for odd n and is the interior minimum for even n > 0
        // (inserted below); and the exponent 0 inside E occurs only with a
        // positive base, where x^0 = 1 lies between the corner values. No
        // corner can be NaN on the admissible domain (negative bases occur
        // only with integer exponents).
        for (std::size_t i = 0u; i < 2u; i++)
        {
            for (std::size_t j = 0u; j < 2u; j++)
            {
                const double r = std::pow(m_interval[i], exponent.m_interval[j]);
                if (!std::isnan(r))
                {
                    results.insert(r);
                }
            }
        }

        // Interior minimum: x^n for an even integer n > 0 attains 0 inside a
        // base interval that strictly spans zero (paper §4.7, reduction to
        // corner formulas, even-exponent case; Lean: `pow_even_span`).
        if (exponentIsPointInteger && eLo > 0.0 && bLo < 0.0 && bHi > 0.0 &&
            std::fmod(eLo, 2.0) == 0.0)
        {
            results.insert(0.0);
        }

        if (results.empty())
        {
            return IntervalNumber(QUIET_NAN);
        }

        return IntervalNumber(*results.begin(), *results.rbegin());
    }

};

// The functions below are defined outside the class. They are inline, so that the header can be
// included in more than one translation unit (SecondTranslationUnit.cpp does so).

/**
 * Global multiplication operator (scalar * interval).
 * 
 * @param x Scalar value
 * @param other Interval
 * @return Resulting interval
 */
inline IntervalNumber operator*(double x, const IntervalNumber& other) noexcept
{
    return IntervalNumber(x) * other;
}

/**
 * Global addition operator (scalar + interval).
 * 
 * @param x Scalar value
 * @param other Interval
 * @return Resulting interval
 */
inline IntervalNumber operator+(double x, const IntervalNumber& other) noexcept
{
    return IntervalNumber(x) + other;
}

/**
 * Global subtraction operator (scalar - interval).
 * 
 * @param x Scalar value
 * @param other Interval
 * @return Resulting interval
 */
inline IntervalNumber operator-(double x, const IntervalNumber& other) noexcept
{
    return IntervalNumber(x) - other;
}

/**
 * Global division operator (scalar / interval).
 * 
 * @param x Scalar value
 * @param other Interval
 * @return Resulting interval
 */
inline IntervalNumber operator/(double x, const IntervalNumber& other) noexcept
{
    return IntervalNumber(x) / other;
}

/**
 * Global absolute value function.
 * 
 * @param other Interval
 * @return Absolute value as interval
 */
inline IntervalNumber abs(const IntervalNumber& other) noexcept
{
    return other.abs();
}

/**
 * Global join (convex hull) of two interval numbers.
 *
 * @param a First interval
 * @param b Second interval
 * @return Smallest interval number containing both
 */
inline IntervalNumber join(const IntervalNumber& a, const IntervalNumber& b) noexcept
{
    return a.join(b);
}

/**
 * Global meet (intersection) of two interval numbers.
 *
 * @param a First interval
 * @param b Second interval
 * @return Intersection, or NaN if the intervals are disjoint
 */
inline IntervalNumber meet(const IntervalNumber& a, const IntervalNumber& b) noexcept
{
    return a.meet(b);
}

/**
 * Global power function (interval ^ scalar).
 * Scalar exponent is converted to interval [exponent, exponent]in.
 * 
 * @param base Base interval
 * @param exponent Scalar exponent
 * @return Resulting interval
 */
inline IntervalNumber pow(const IntervalNumber& base, double exponent) noexcept
{
    return base.pow(IntervalNumber(exponent));
}

/**
 * Global power function (interval ^ interval).
 * 
 * @param base Base interval
 * @param exponent Exponent interval
 * @return Resulting interval
 */
inline IntervalNumber pow(const IntervalNumber& base, const IntervalNumber& exponent) noexcept
{
    return base.pow(exponent);
}

#endif /* INTERVALNUMBER_HPP_ */
